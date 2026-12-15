"""Replay the 66-block record's two integer interval checks in Lean 4.36.0.

Run with python3 -B replay_record.py record_cert_0867.json.
Python serializes the dyadic input, proposes upper bounds and profile floors,
and generates two temporary Lean modules. The kernel checks the integer
inequalities. The correspondence of these computations with the real-valued
predicates in the analytic bridge remains a separate proof obligation.
"""

import json
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

# Gram amplitudes have denominator dividing W. Q resolves the geometric grid,
# its squares times the dyadic widths, and the Gaussian charge at the cutoff.
W = 2**52
Q = 2**352 * 10**6
S = 2**12
FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def scaled(x, denominator):
    value = Fraction(x) * denominator
    if value.denominator != 1:
        raise ValueError(f"{x} is not representable with denominator {denominator}")
    return value.numerator


def pack(values, width=56):
    if any(not 0 <= x < 2**width for x in values):
        raise ValueError("field does not fit its packed width")
    return hex(sum(x << (width * i) for i, x in enumerate(values)))


def sqrt_up(n):
    return math.isqrt(n - 1) + 1 if n else 0


ARITHMETIC = """import Init

namespace S7Record
def Q : Nat := 2^352 * 10^6
def S : Nat := 2^12
def W : Nat := 2^52
def T : Nat := 2^21
def up (a b : Nat) := (a+b-1)/b
def digit (v w i : Nat) := v >>> (w*i) % 2^w
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n
def sqUp : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => sqUp n (up (a*a) Q)
-- exp(-x) ≤ (1 + x/65536)^(-65536). Round the reciprocal and each square up.
def decay (x : Nat) := sqUp 16 (up (Q*Q*65536) (Q*65536+x))
def mono (x j : Nat) :=
  let r := max (j*Q) x
  up (r^j * decay r) (Q^j)
"""


def arithmetic(data):
    p = [scaled(x, Q) for x in data["p"]]
    y = [scaled(x, Q) for x in data["y"]]
    if len(p) != 12 or len(y) != 14 or list(map(Fraction, data["orders"])) != list(range(7)):
        raise ValueError("unexpected radial dictionary")
    den = 31415**3 * Q
    pref = [sqrt_up(((10000 * x)**3 + den - 1) // den) for x in p]
    lag = [[S], [3 * S // 2, -S]]
    for n in range(1, 12):
        v, u = lag[-1], lag[-2]
        lag.append([((4*n+3)*c - n*(2*n+1)*d) // 2 - e
                    for c, d, e in zip(v + [0], u + [0, 0], [0] + v, strict=True)])
    coef = [abs(r[j]) if j < len(r) else 0 for r in lag for j in range(13)]
    yield ARITHMETIC
    for name, values, width in [("p", p, 400), ("y", y, 400), ("pref", pref, 400), ("coef", coef, 56)]:
        yield f"def {name} (i : Nat) := digit {pack(values, width)} {width} i"
    yield """
def c (k j : Nat) := coef (13*k+j)
def coefficientsOK : Bool :=
  c 0 0 == S && c 1 0 == 3*S/2 && c 1 1 == S &&
  every (fun k => every (fun j => decide (j ≤ k) || c k j == 0) 13) 13 &&
  every (fun i =>
    let n := i+1
    every (fun j => 2*c (n+1) j + n*(2*n+1)*c (n-1) j ==
      (4*n+3)*c n j + (if j == 0 then 0 else 2*c n (j-1))) (n+2)) 11
def lag (k x : Nat) := up (total (fun j => c k j * mono x j) (k+1)) S
def yp (i : Nat) := up (y i * y i * 10000) (4*31415*Q)
-- π > 3.1415 controls both families of prefactors.
def widthOK : Bool :=
  every (fun i => decide (13*Q ≤ p i * 768^2) && decide (2*y 0 ≤ p i*768) &&
    decide ((10000*p i)^3 ≤ pref i ^ 2 * 31415^3 * Q)) 12 &&
  y 0 == Q/256 && y 13 == 500*Q &&
  every (fun i => decide (y 0 ≤ y i) && decide (y i ≤ 500*Q)) 14 &&
  every (fun i => decide (2*p i ≤ 500^2*Q)) 12
def normsOK (n r im v : Nat) :=
  every (fun i => decide ((digit r 56 i)^2 + (digit im 56 i)^2 ≤ (digit v 56 i)^2)) n
def Epair (v : Nat) :=
  let a := fun k => total (fun i => digit v 56 (1+7*i+k)) 12
  let b := fun l => total (fun j => digit v 56 (1+7*j+l) * pref j) 12
  total (fun k => a k * total (fun l => b l * lag (k+l) 0) 7) 7
def Ypair (v : Nat) :=
  total (fun i => digit v 56 (1+i) * y i) 14 *
    total (fun j => digit v 56 (1+j) * yp j) 14
-- Each column sum is below 222 * 2^112 < 2^128. Thus no carry can
-- propagate between columns when the packed products are added.
def packed (n v : Nat) :=
  digit v 56 0 * total (fun i => digit v 56 (i+1) * 2^(128*i)) n
-- The only allowed nonzero slow column is a negative real product in
-- the unmodulated block. Read its magnitude directly from the input.
def slow (base opposite : Bool) (r im : Nat) : Nat :=
  if base && opposite && digit im 56 0 == 0 && digit im 56 1 == 0
    then digit r 56 0 * digit r 56 1 else 0
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem widths : widthOK = true := by decide +kernel
theorem coefficients : coefficientsOK = true := by decide +kernel
"""
    if len(data["blocks"]) != 66:
        raise ValueError("expected 66 blocks")
    rows = {"E": [], "Y": []}
    for block in data["blocks"]:
        for r, im in zip(block["factors"], block["imag"], strict=True):
            a = [scaled(x, W) for x in r]
            b = [scaled(x, W) for x in im]
            norms = [sqrt_up(x*x + y*y) for x, y in zip(a, b, strict=True)]
            rows[block["kind"]].append((block["mod"] == "base", a, b, norms))
    for kind, entries in rows.items():
        count, size = (200, 85) if kind == "E" else (22, 15)
        if len(entries) != count:
            raise ValueError("unexpected Gram rank")
        checks, pairs, packs, slow = [], [], [], []
        weights = [0] * (size - 1)
        for i, (base, a, b, norms) in enumerate(entries):
            if len(norms) != size:
                raise ValueError("unexpected Gram row length")
            name = f"{kind}{i}"
            r, im = pack(list(map(abs, a))), pack(list(map(abs, b)))
            yield f"def {name} : Nat := {pack(norms)}"
            checks.append(f"normsOK {size} {r} {im} {name}")
            if kind == "Y":
                sign = a[0] * a[1] < 0
                yield f"def slow{i} := slow {str(base).lower()} {str(sign).lower()} {r} {im}"
                checks.append(f"(digit {name} 56 1 == 0 || decide (0 < slow{i}))")
                slow.append(f"slow{i}")
            pairs.append(f"{kind}pair {name}")
            packs.append(f"packed {size - 1} {name}")
            for j, z in enumerate(norms[1:]):
                weights[j] += norms[0] * z
        if slow:
            yield "def slowMagnitude := " + " + ".join(slow)
        yield f"def {kind}norms := " + " &&\n  ".join(checks)
        yield f"def {kind}pairs := " + " +\n  ".join(pairs)
        yield f"def {kind}weights : Nat := {pack(weights, 128)}"
        yield f"def {kind}wt (i : Nat) := digit {kind}weights 128 i"
        yield f"def {kind}packed := " + " +\n  ".join(packs)
        yield (f"theorem {kind}Gram : {kind}norms = true ∧ {kind}packed = {kind}weights "
               ":= by decide +kernel")
    yield "end S7Record"


PANELS = """import Arithmetic
namespace S7Record
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def fast := total (fun j =>
    let i := j+1
    Ywt i * y i ^ 2 * decay ((y i - y 0)*768)) 13

-- 4π ≤ 16. The comparison uses common denominator S * W² * Q³.
def gaussian := 16 * 768 * Q * total (fun i =>
    let x := p i * 768^2
    pref i * decay (x/2) * total (fun k =>
      Ewt (7*i+k) * total (fun j => c k j * up (x^j) (Q^j)) (k+1)) 7) 12

def directOK : Bool :=
  slowMagnitude == (W/32768)*(W/8) &&
  decide (gaussian + S*fast < S*slowMagnitude*y 0^2*Q)
theorem direct : directOK = true := by decide +kernel

def EP := Epairs + total (fun j => Ewt j * pref (j/7) * lag (j%7) 0) 84
def YS := total (fun i => Ywt i * yp i) 14

def contact (a b : Nat) :=
  b * total (fun i =>
      let x := p i * a * a / Q^2
      pref i * total (fun k =>
        Ewt (7*i+k) * total (fun j => c k j * mono x j) (k+1)) 7) 12 +
  S*Q * total (fun i => Ywt i * yp i * decay (y i*a/Q)) 14

-- The strip comparison clears the common denominator S * W² * Q³ * T⁵.
def fits (a b h : Nat) :=
  decide (Q^3*W^2*S*T^2 + 2*(contact a b*T^3 + S*(YS*Q^2*T+b*(Ypairs*T+EP))) ≤ h*Q^2*W^2*S*T^5)
-- A linear segment attains its minimum on the overlap at one of the two clipped endpoints.
def floors (a b h n xs vs : Nat) :=
  let x := fun i => digit xs 56 i * (Q/2^35)
  let v := fun i => digit vs 56 i * (Q/2^48)
  decide (x 0 ≤ a) && decide (b ≤ x n) && every (fun j =>
    let l := x j
    let r := x (j+1)
    let check := fun u => decide (h*(r-l) ≤ (r-u)*v j + (u-l)*v (j+1))
    decide (l < r) && decide (l < b) && decide (a < r) && check (max a l) && check (min b r)) n
def next (a : Nat) := min (768*Q) (a+max (21*Q/16000) (a/4))
"""


def panels(data):
    yield PANELS
    knots = [scaled(x, 2**35) for x in data["knots"]]
    heights = [scaled(x, 2**48) for x in data["h"]]
    xs = [x * (Q // 2**35) for x in knots]
    vs = [v * (Q // 2**48) for v in heights]
    if len(xs) != len(vs) or xs[0] != 0 or xs[-1] <= 768 * Q or any(
        x >= y for x, y in zip(xs, xs[1:])
    ):
        raise ValueError("invalid profile domain")

    def floor_at(j, x):
        return ((xs[j+1]-x)*vs[j] + (x-xs[j])*vs[j+1]) // (xs[j+1]-xs[j])

    a, checks = 0, []
    while a < 768 * Q:
        i = len(checks)
        b = min(768 * Q, a + max(21 * Q // 16000, a // 4))
        ids = [j for j in range(len(xs) - 1) if xs[j] < b and a < xs[j+1]]
        h = min(min(floor_at(j, max(a, xs[j])), floor_at(j, min(b, xs[j+1]))) for j in ids)
        span = slice(ids[0], ids[-1] + 2)
        px, pv = pack(knots[span]), pack(heights[span])
        yield f"def a{i} : Nat := {a}"
        yield f"def h{i} : Nat := {h}"
        yield f"def floors{i} := floors a{i} (next a{i}) h{i} {len(ids)} {px} {pv}"
        checks.append(f"(next a{i} == a{i+1} && floors{i} && fits a{i} a{i+1} h{i})")
        a = b
    if len(checks) != 58:
        raise ValueError("unexpected panel count")
    yield "def a58 := 768*Q"
    yield "def panelsOK := a0 == 0 &&\n  " + " &&\n  ".join(checks)
    yield "theorem panels : panelsOK = true := by decide +kernel"
    yield "end S7Record"


AUDIT = """import Lean
import Panels
open Lean
run_cmd do
  let env ← getEnv
  for target in [`Arithmetic, `Panels] do
    let some idx := env.header.moduleNames.idxOf? target | throwError "missing {target}"
    let mut count := 0
    for (n, ci) in env.constants.map₁.toList ++ env.constants.map₂.toList do
      unless env.getModuleIdxFor? n == some idx do continue
      count := count + 1
      if ci.isUnsafe then throwError "unsafe {n}"
      match ci with
      | .axiomInfo _ | .opaqueInfo _ => throwError "forbidden {n}"
      | _ => pure ()
      for a in (← Lean.collectAxioms n) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} depends on {a}"
    if count == 0 then throwError "empty {target}"
    IO.println s!"Lean.collectAxioms {target}: {count} declarations, nonstandard=0"
#print axioms S7Record.widths
#print axioms S7Record.coefficients
#print axioms S7Record.EGram
#print axioms S7Record.YGram
#print axioms S7Record.direct
#print axioms S7Record.panels
"""


def main(path):
    data = json.loads(path.read_text())
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    lean = Path(prefix) / "bin" / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name, lines in [("Arithmetic", arithmetic(data)), ("Panels", panels(data)), ("Audit", [AUDIT])]:
            source = name + ".lean"
            (Path(tmp) / source).write_text("\n".join(lines) + "\n")
            subprocess.run([lean, *FLAGS, "-o", name + ".olean", source], cwd=tmp, env=env, check=True)
    print("Integer interval checks passed for 66 blocks and 58 radial panels.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
