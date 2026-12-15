"""Run from this directory with the Lake packages directory as argument."""
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


def audit(modules, dest):
    imports = "".join(f"import {m}\n" for m in modules)
    names = ", ".join(f"`{m}" for m in modules)
    dest.write_text(imports + """
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localModules : Array Name := #[""" + names + """]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut seen := NameSet.empty
  let mut origins := NameSet.empty
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if localModules.contains mod then
      origins := origins.insert mod
      for name in data.constNames do
        count := count + 1
        for a in ← collectAxioms name do
          unless allowed.contains a do throwError "unexpected logical dependency {a} in {name}"
          seen := seen.insert a
  for m in localModules do
    unless origins.contains m do throwError "missing module {m}"
  logInfo m!"Lean.collectAxioms modules={localModules.size} declarations={count} axioms={seen.toArray.qsort Name.lt} nonstandard=0"
""")


def build(packages, out, jobs):
    modules = sorted(p.stem for p in Path(".").glob("*.lean"))
    paths = {name: Path(f"{name}.lean") for name in modules}
    paths["Audit"] = out / "Audit.lean"
    audit(modules, paths["Audit"])
    deps = {m: set(re.findall(r"^import (\w+)$", p.read_text(), re.M)) & paths.keys()
            for m, p in paths.items()}
    libs = sorted(packages.glob("*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1",
               ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0",
               LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
    subprocess.run(["lean", "--version"], env=env, check=True)

    def compile_one(name):
        stats = out / f"{name}.time"
        cmd = ["/usr/bin/time", "-f", "%e %M", "-o", str(stats),
               "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
               "-DwarningAsError=true", "-o", str(out / f"{name}.olean"), str(paths[name])]
        result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True)
        if result.stdout:
            print(result.stdout, flush=True, end="")
        result.check_returncode()
        elapsed, rss = stats.read_text().split()
        print(f"{name} wall_s={elapsed} peak_KiB={rss}", flush=True)
        return int(rss)

    def is_check(name):
        return re.match(r"^(Check|Five[0-9]|Bound[0-9]|Support[0-9])", name) is not None

    done, running = {}, {}
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while deps or running:
            ready = [m for m in deps if deps[m] <= done.keys()]
            ready.sort(key=lambda m: (is_check(m), "_102" not in m, m))
            for m in ready[:jobs-len(running)]:
                running[pool.submit(compile_one, m)] = m
                del deps[m]
            if not running:
                raise ValueError(f"cycle in {deps}")
            for fut in concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED).done:
                done[running.pop(fut)] = fut.result()
    checks = [rss for name, rss in done.items() if is_check(name)]
    print(f"modules={len(modules)} workers={jobs} peak_KiB={max(done.values())} "
          f"checks={len(checks)} check_peak_KiB={max(checks)} wall_s={time.monotonic()-start:.2f}")


if __name__ == "__main__":
    start = time.monotonic()
    root = Path(__file__).resolve().parent
    packages = Path(sys.argv[1]).resolve(strict=True)
    os.chdir(root)
    with tempfile.TemporaryDirectory(dir=root) as work:
        build(packages, Path(work), 10)
