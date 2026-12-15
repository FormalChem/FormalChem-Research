#!/usr/bin/env -S python3 -B
"""Build the fluorine exterior modules and optionally audit their public theorems."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
from resource import RUSAGE_CHILDREN, getrusage
import subprocess
from time import perf_counter

from build_second_period import BUILD, ROOT, SOURCE, lake_workspace, module_theorems

PACKAGE = "W4Ionization.SecondPeriod"
MODULES = ("FluorineExteriorMatrix", "FluorineExteriorCert", "FluorineExteriorBridge")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool)\b")


def run(command, workspace, env):
    start = perf_counter()
    subprocess.run(command, check=True, cwd=workspace, env=env)
    return perf_counter() - start


def public_theorems(queue, workspace, env):
    modules = [f"{PACKAGE}.{name}" for name in MODULES]
    names = module_theorems(queue, workspace, env, modules)
    if not all(names.values()):
        raise RuntimeError("The Lean environment reported a module without public theorems")
    return names


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="Audit each public theorem")
    args = parser.parse_args()

    start = perf_counter()
    workspace = lake_workspace()
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    env["PATH"] = f"{Path.home() / '.elan/bin'}{os.pathsep}{env['PATH']}"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.setdefault("CRNT_LEAN_THREADS", "2")
    env.setdefault("CRNT_LAKE_JOBS", "1")
    queue = ROOT / "scripts/build_queue.sh"
    audit = ROOT / "scripts/verify_axioms.sh"
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, env=env, text=True
    ).strip()
    env["LEAN_PATH"] = os.pathsep.join((lean_path, str(BUILD)))

    output = BUILD.joinpath(*PACKAGE.split("."))
    output.mkdir(parents=True, exist_ok=True)
    for module in MODULES:
        src = SOURCE.joinpath(*PACKAGE.split("."), f"{module}.lean")
        code = src.read_text(encoding="utf-8")
        match = FORBIDDEN.search(code)
        if match:
            raise SystemExit(f"{src}: forbidden token {match[0]}")
        elapsed = run(
            [
                queue, "lake", "env", "lean", "-DwarningAsError=true",
                f"--root={SOURCE}", "-o", output / f"{module}.olean", src,
            ],
            workspace, env,
        )
        print(f"COMPILE PASS {module} {elapsed:.3f}s", flush=True)

    build_end = perf_counter()
    peak_rss = getrusage(RUSAGE_CHILDREN).ru_maxrss
    print(f"BUILD PASS {len(MODULES)} modules, zero forbidden tokens, "
          f"{build_end - start:.3f}s build wall, {peak_rss} KiB peak child RSS", flush=True)
    if args.audit:
        theorems = public_theorems(queue, workspace, env)
        with ThreadPoolExecutor(max_workers=len(theorems)) as executor:
            audits = [
                executor.submit(
                    subprocess.run, [audit, module, *names], cwd=workspace, env=env,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                )
                for module, names in theorems.items()
            ]
            results = [future.result() for future in audits]
        for result in results:
            print(result.stdout, end="", flush=True)
        for result in results:
            result.check_returncode()
        print(f"AUDIT PASS {sum(map(len, theorems.values()))} public theorems, "
              f"{perf_counter() - build_end:.3f}s audit wall, "
              f"{getrusage(RUSAGE_CHILDREN).ru_maxrss} KiB overall peak child RSS", flush=True)


if __name__ == "__main__":
    main()
