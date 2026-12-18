"""Build the helium dianion modules and audit each public theorem at its origin."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import time


MODULE = "W4Ionization.HeliumDianion"

TRACK = Path(__file__).resolve().parents[1]
REPO = TRACK.parents[2]
LEAN_ROOT = REPO / "lean/Conjectures/UniversalIonization/Stage7/lean"
BUILD = TRACK / ".build"
MODULE_PATH = Path(*MODULE.split("."))
MODULES = (
    "Bernstein",
    "OuterThree",
    "HeliumTrial",
    "He4Screen",
    "He4Riccati",
    "He4RiccatiData",
    "He4Geometry",
    "He4Support",
    "He4Box",
    "He4Leaf",
    "He4Tree",
    "He4TreeData1",
    "He4TreeData2",
    "He4TreeData3",
    "He4TreeData4",
    "He4TreeData",
    "He4Main",
)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool)\b")
LOCAL_IMPORT = re.compile(r"^import " + re.escape(MODULE) + r"\.([A-Za-z0-9_]+)\b", re.MULTILINE)
PUBLIC_THEOREM = re.compile(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE)


def lake_workspace():
    def has_cache(root):
        return (root / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file()

    if has_cache(REPO):
        return REPO
    dotgit = REPO / ".git"
    if dotgit.is_file():
        marker, _, location = dotgit.read_text().strip().partition(": ")
        git_dir = (REPO / location).resolve()
        if marker == "gitdir" and git_dir.parent.name == "worktrees":
            checkout = git_dir.parents[2]
            settings = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
            if has_cache(checkout) and all(
                (checkout / file).read_bytes() == (REPO / file).read_bytes()
                for file in settings
            ):
                return checkout
    raise SystemExit("Mathlib cache missing from this worktree and its matching main checkout")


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
        namespace = f"{MODULE}.Bernstein" if name == "Bernstein" else MODULE
        declarations[name] = [f"{namespace}.{decl}" for decl in PUBLIC_THEOREM.findall(contents)]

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
    def build_module(name, prerequisites_ready):
        for prerequisite in prerequisites_ready:
            prerequisite.result()
        source = sources[name]
        output = outputs[name]
        prerequisites = [source, *cache_inputs, *(outputs[dep] for dep in imports[name])]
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
    with ThreadPoolExecutor(max_workers=4) as executor:
        scheduled = {}
        for name in sources:
            prerequisites_ready = [scheduled[dep] for dep in imports[name]]
            scheduled[name] = executor.submit(build_module, name, prerequisites_ready)
        for compilation in scheduled.values():
            compilation.result()

    if args.audit:
        def audit_module(entry):
            name, theorems = entry
            if theorems:
                elapsed = run([audit, f"{MODULE}.{name}", *theorems], env, workspace)
                print(f"Audited {MODULE}.{name} in {elapsed:.2f}s including queue wait", flush=True)

        with ThreadPoolExecutor(max_workers=4) as executor:
            list(executor.map(audit_module, declarations.items()))
        print(f"PASS {sum(map(len, declarations.values()))} public theorems", flush=True)


if __name__ == "__main__":
    main()
