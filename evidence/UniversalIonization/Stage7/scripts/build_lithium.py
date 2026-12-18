"""Build the lithium dianion modules and audit each public theorem at its origin."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import time

from build_helium import FORBIDDEN, lake_workspace


MODULE = "W4Ionization.LithiumDianion"

TRACK = Path(__file__).resolve().parents[1]
REPO = TRACK.parents[2]
LEAN_ROOT = REPO / "lean/Conjectures/UniversalIonization/Stage7/lean"
BUILD = TRACK / ".build"
MODULE_PATH = Path(*MODULE.split("."))
MODULES = (
    "Li5Parameters", "Li5Screen", "Li5Harmonics", "Li5Box", "LiGe6Data", "LiGe6",
    "Li5Riccati", "Li5RiccatiInt", "Li5RiccatiDataS0", "Li5RiccatiDataS1", "Li5RiccatiDataS2",
    "Li5RiccatiDataP0", "Li5RiccatiData", "Li5Tail", "Li5Coordinate", "Li5Interpolation", "Li5FarPair",
    "Li5Barta", "Li5BartaForm", "Li5Model", "Li5Support", "Li5PairCheck", "Li5Leaf", "Li5Tree", "Li5Witness", "Li5Angular", "Li5Main",
)
LOCAL_IMPORT = re.compile(r"^import " + re.escape(MODULE) + r"\.([A-Za-z0-9_]+)\b", re.MULTILINE)
PUBLIC_THEOREM = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)\b", re.MULTILINE)


def run(command, env, cwd):
    started = time.monotonic()
    result = subprocess.run(command, env=env, cwd=cwd, check=False)
    if result.returncode:
        raise SystemExit(result.returncode)
    return time.monotonic() - started


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="audit all public Lean theorems")
    args = parser.parse_args()

    sources = {name: LEAN_ROOT / MODULE_PATH / f"{name}.lean" for name in MODULES}
    declarations = {}
    imports = {}
    for name, source in sources.items():
        contents = source.read_text(encoding="utf-8")
        imports[name] = LOCAL_IMPORT.findall(contents)
        match = FORBIDDEN.search(contents)
        if match:
            raise SystemExit(f"{source}:{contents.count(chr(10), 0, match.start()) + 1}: {match[0]}")
        declarations[name] = [f"{MODULE}.{decl}" for decl in PUBLIC_THEOREM.findall(contents)]

    workspace = lake_workspace()
    (BUILD / MODULE_PATH).mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}{os.pathsep}{env['PATH']}"
    env.update(CRNT_BUILD_SLOTS="8", CRNT_LEAN_THREADS="2", CRNT_LAKE_JOBS="1", TMPDIR=str(BUILD))
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, env=env, text=True
    ).strip()
    env["LEAN_PATH"] = f"{lean_path}{os.pathsep}{BUILD}"

    print(f"Lake workspace {workspace}", flush=True)
    queue = REPO / "scripts/build_queue.sh"
    audit = REPO / "scripts/verify_axioms.sh"
    outputs = {name: BUILD / MODULE_PATH / f"{name}.olean" for name in sources}
    cache_inputs = [REPO / file for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    cache_inputs.append(workspace / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean")

    def build_module(name):
        source = sources[name]
        output = outputs[name]
        external = re.findall(r"^import (W4Ionization\.(?!LithiumDianion\.)[\w.]+)", source.read_text(), re.M)
        prerequisites = [source, *cache_inputs, *(outputs[dep] for dep in imports[name]),
                         *(BUILD / (mod.replace(".", "/") + ".olean") for mod in external)]
        if output.is_file() and all(
            dep.stat().st_mtime_ns <= output.stat().st_mtime_ns for dep in prerequisites
        ):
            print(f"Cached {MODULE}.{name}", flush=True)
            return
        elapsed = run(
            [queue, "lake", "env", "lean", "-DwarningAsError=true", f"--root={LEAN_ROOT}",
             "-o", output, source],
            env, workspace,
        )
        print(f"Built {MODULE}.{name} in {elapsed:.2f}s including queue wait", flush=True)
    def audit_module(name):
        elapsed = run([audit, f"{MODULE}.{name}", *declarations[name]], env, workspace)
        print(f"Audited {MODULE}.{name} in {elapsed:.2f}s including queue wait", flush=True)

    graph = TopologicalSorter(imports)
    graph.prepare()
    failed = set()
    audits = {}
    with ThreadPoolExecutor(max_workers=4) as compiler, ThreadPoolExecutor(max_workers=8) as auditor:
        running = {}
        while graph.is_active():
            for name in graph.get_ready():
                if failed.intersection(imports[name]):
                    print(f"Skipped {name}, failed prerequisite", flush=True)
                    failed.add(name)
                    graph.done(name)
                else:
                    running[compiler.submit(build_module, name)] = name
            if running:
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    name = running.pop(future)
                    if (error := future.exception()) is not None:
                        print(f"Build failed {name}: {error}", flush=True)
                        failed.add(name)
                    elif args.audit and declarations[name]:
                        audits[name] = auditor.submit(audit_module, name)
                    graph.done(name)
        for future in audits.values():
            future.result()

    if args.audit:
        count = sum(len(declarations[name]) for name in audits)
        print(f"Audited {count} public theorems", flush=True)
    if failed:
        raise SystemExit("Incomplete build: " + ", ".join(sorted(failed)))
    print(f"PASS {len(sources)} modules, zero forbidden tokens", flush=True)


if __name__ == "__main__":
    main()
