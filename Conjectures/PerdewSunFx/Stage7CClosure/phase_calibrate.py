"""Time Phase.check on the exported panels in one CPU process per band.

This numerical calibration compiles Lean as a standalone program. Its return
value never enters a proof term. The independent kernel build uses verify.py.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import verify


DRIVER = """import Stage7CClosure.PhaseCheck
open Stage7C.Phase
def parse (s : String) : Panel :=
  let values := (s.splitOn " ").toArray
  let n := fun i : Nat => values[i]!.toNat!
  let b := fun i : Nat => Stage7C.Signed.Range.mk values[i]!.toInt! values[i+1]!.toInt!
  ⟨n 0,n 1,n 2,⟨b 3,b 5,b 7,b 9⟩,Array.ofFn fun j : Fin 17 => n (11+j.val)⟩
def main (args : List String) : IO Unit := do
  for path in args do
    let lines := (← IO.FS.lines path).toList
    let ab := lines.head!.splitOn " "
    let ps := lines.tail.map parse
    let a := ab[0]!.toNat!
    let b := ab[1]!.toNat!
    let t ← IO.monoMsNow
    let ok := check a b ps
    let dt := (← IO.monoMsNow) - t
    IO.println s!"{path} leaves={ps.length} nodes={289*ps.length} check={ok} ms={dt}"
    if !ok then throw (IO.userError "panel check failed")
"""


def compile_lean(tmp, env):
    files = verify.dependencies(verify.sources(), ["Stage7CClosure.PhaseCheck"])
    driver = tmp / "Runtime.lean"
    driver.write_text(DRIVER)
    files["Runtime"] = tmp, driver
    objects = []
    seen = set()

    def emit(name):
        if name in seen:
            return
        seen.add(name)
        root, source = files[name]
        for line in source.read_text().splitlines():
            if line.startswith("import ") and line[7:] in files:
                emit(line[7:])
        module = tmp / name.replace(".", "/")
        module.parent.mkdir(exist_ok=True, parents=True)
        c = module.with_suffix(".c")
        o = module.with_suffix(".o")
        subprocess.run(["lean", *verify.FLAGS, "-R", root, "-o", module.with_suffix(".olean"),
                        "-c", c, source], cwd=verify.ROOT, env=env, check=True)
        subprocess.run(["leanc", "-O2", "-c", c, "-o", o], cwd=verify.ROOT, env=env, check=True)
        objects.append(o)

    emit("Runtime")
    exe = tmp / "calibrate"
    subprocess.run(["leanc", "-O2", "-o", exe, *objects], cwd=verify.ROOT, env=env, check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--bands", type=int, nargs="+", default=[58, 75, 125])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="phase-") as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(tmp), LEAN_NUM_THREADS="1",
                   PYTHONDONTWRITEBYTECODE="1")
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
        subprocess.run([sys.executable, "-B", verify.HERE / "phase_check.py", args.archive,
                        "--output", tmp, "--panels", "--bands", *map(str, args.bands)],
                       check=True, env=env)
        exe = compile_lean(tmp, env)
        for band in args.bands:
            subprocess.run(["/usr/bin/time", "-f", "wall_s=%e cpu_s=%U peak_KiB=%M",
                            exe, f"panel{band:03}.txt"], cwd=tmp, check=True, env=env)


if __name__ == "__main__":
    main()
