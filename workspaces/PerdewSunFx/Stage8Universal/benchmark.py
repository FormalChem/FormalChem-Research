"""Measure the packed integer operations separately from proof of the profile bounds.

The ten direct-chart samples use right children of angular splits. Each input
row is checked against the corresponding D128 root. Profile coefficients are
supplied inputs to this benchmark. These timings do not certify the profiles.
"""
import argparse
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

import verify


ROOTS = [(0, 10), (1, 11), (5, 14), (16, 23), (23, 24),
         (0, 25), (1, 35), (7, 40), (12, 45), (20, 49)]
SETTINGS = """set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
"""
PROFILE = """set_option profiler true
set_option profiler.threshold 5
"""
OPEN = """open Stage8Universal.Core Stage8Universal.D128 Stage8Universal.D128.Basis
"""
TOOLS = """import Stage8Universal.Core.RootsD128_0
import Stage8Universal.Core.PackedLeaf
""" + SETTINGS + OPEN + """
def rowPack (j : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i =>
    let raw := Nat.land (Nat.shiftRight x (64*j)) (2^64-1)
    let digit := (raw + B + 220 - 2^63) * binom 60 i * binom 60 j
    Nat.add digit (Nat.shiftLeft (rowPack j xs (i+1)) 416)

def repack (g : List Nat) := (List.range 61).map fun j => rowPack j g 0

open Lean in
macro "inputRows " i:num j:num : term => do
  let rows := repack (gridTable i.getNat j.getNat)
  let data ← rows.toArray.mapM proposedNat
  `([$data,*])

def leafCheck (i j : Nat) (g h : List Nat) : Bool :=
  let (r,t) := radialGrid[i]?.getD (0,0)
  let (u,v) := angleGrid[j]?.getD (0,0)
  Packed.directRight (r >>> 25) (t >>> 25) ((u+v) >>> 26) (v >>> 25) g h
"""


def bench(tmp, env):
    def run(name, code):
        print(name, flush=True)
        src = tmp / (name + ".lean")
        src.write_text(code)
        subprocess.run(["/usr/bin/time", "-f", "wall_s=%e peak_KiB=%M",
                        "lean", *verify.FLAGS, "-R", tmp, "-o", src.with_suffix(".olean"), src],
                       cwd=verify.HERE, env=env, check=True, stderr=subprocess.STDOUT)

    run("BenchTools", TOOLS)
    data = "import BenchTools\n" + SETTINGS + OPEN
    link = "import BenchData\n" + SETTINGS + OPEN + PROFILE
    checks = []
    samples = json.loads((verify.HERE / "DirectSamples.json").read_text())
    for k, sample in enumerate(samples):
        i, j, hs = sample["i"], sample["j"], sample["profile"]
        if len(hs) != 99 or min(hs) < 0:
            raise ValueError((i, j))
        packed = [sum((hs[a*9+b] * math.comb(10, a) * math.comb(8, b)) << (416*a)
                      for a in range(11)) for b in range(9)]
        data += f"def gg{k} : List Nat := inputRows {i} {j}\n"
        data += f"def hh{k} : List Nat := [" + ", ".join(map(hex, packed)) + "]\n"
        link += f"theorem link{k} : repack g{i}_{j} = gg{k} := by decide +kernel\n"
        link += f"#print axioms link{k}\n"
        checks.append(f"leafCheck {i} {j} gg{k} hh{k}")
    run("BenchData", data)
    run("WeightRoots", link)
    run("DirectLeaves", "import BenchData\n" + SETTINGS + OPEN + PROFILE +
        "theorem leaves : (" + " && ".join(checks) + ") = true := by decide +kernel\n" +
        "#print axioms leaves\n")
    code = "".join(f"import Stage8Universal.Core.RootsD128_{i}\n" for i in range(8))
    code += SETTINGS + OPEN + PROFILE
    for i, j in ROOTS:
        code += f"theorem cell{i}_{j} : checkGrid {i} {j} g{i}_{j} = true := by decide +kernel\n"
        code += f"#print axioms cell{i}_{j}\n"
    run("RootProducts", code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--objects", type=Path, help="reuse an existing Lean build for timing only")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="packed-") as d:
        tmp = Path(d)
        path = [tmp] + ([args.objects.resolve(strict=True)] if args.objects else [])
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, path)),
                   PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"],
                   LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
        version = subprocess.check_output(["lean", "--version"], env=env, text=True, cwd=verify.HERE)
        print(version.strip(), flush=True)
        if "version " + verify.VERSION + "," not in version:
            raise SystemExit("unexpected Lean version")
        if not args.objects:
            files = {"Stage8Universal.Core." + p.stem: (verify.BASE, p)
                     for p in verify.HERE.glob("Core/*.lean")}
            verify.scan(files)
            verify.build(tmp, env, files, 16)
        bench(tmp, env)


if __name__ == "__main__":
    main()
