"""Build the sharp helium modules with the queue and audit each theorem at its origin."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

from build_helium import BUILD, FORBIDDEN, LEAN_ROOT, REPO, lake_workspace, run


MODULE = "W4Ionization.HeliumSharp"
MODULE_PATH = Path(*MODULE.split("."))
IMPORT = re.compile(r"^import W4Ionization\.HeliumSharp\.(\w+)$", re.MULTILINE)
THEOREM = re.compile(r"^(?:theorem|lemma)\s+([\w.']+)", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    workspace = lake_workspace()
    output = BUILD / MODULE_PATH
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, CRNT_BUILD_SLOTS="8", CRNT_LEAN_THREADS="2", CRNT_LAKE_JOBS="1",
               TMPDIR=str(BUILD))
    env["PATH"] = f"{Path.home() / '.elan/bin'}{os.pathsep}{env['PATH']}"
    base_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, env=env, text=True
    ).strip()
    env["LEAN_PATH"] = base_path + os.pathsep + str(BUILD)
    sources = {p.stem: p for p in sorted((LEAN_ROOT / MODULE_PATH).glob("*.lean"))}
    if "HeliumSharpMain" not in sources:
        raise SystemExit("Missing HeliumSharpMain.lean")
    deps = {}
    declarations = {}
    for name, path in sources.items():
        code = path.read_text()
        match = FORBIDDEN.search(code)
        if match:
            raise SystemExit(f"{path}:{code.count(chr(10), 0, match.start())+1}: {match[0]}")
        deps[name] = set(IMPORT.findall(code))
        declarations[name] = [f"{MODULE}.{decl}" for decl in THEOREM.findall(code)]

    print(f"Lake workspace {workspace}", flush=True)
    queue = REPO / "scripts/build_queue.sh"
    audit = REPO / "scripts/verify_axioms.sh"

    def build(name):
        elapsed = run([queue, "lake", "env", "lean", "-DwarningAsError=true",
                       f"--root={LEAN_ROOT}", "-o", output / f"{name}.olean", sources[name]],
                      env, workspace)
        print(f"Built {MODULE}.{name} in {elapsed:.2f}s including queue wait", flush=True)
        return name

    unknown = set().union(*deps.values()) - sources.keys()
    if unknown:
        raise SystemExit(f"Missing source modules: {sorted(unknown)}")
    order = TopologicalSorter(deps)
    order.prepare()
    with ThreadPoolExecutor(max_workers=3) as pool:
        pending = set()
        while order.is_active():
            pending.update(pool.submit(build, name) for name in order.get_ready())
            finished, pending = wait(pending, return_when=FIRST_COMPLETED)
            order.done(*(future.result() for future in finished))
        if args.audit:
            def check(name):
                if declarations[name]:
                    elapsed = run([audit, f"{MODULE}.{name}", *declarations[name]], env, workspace)
                    print(f"Audited {MODULE}.{name} in {elapsed:.2f}s including queue wait", flush=True)
            list(pool.map(check, sources))
            print(f"PASS {sum(map(len, declarations.values()))} public theorems", flush=True)


if __name__ == "__main__":
    main()
