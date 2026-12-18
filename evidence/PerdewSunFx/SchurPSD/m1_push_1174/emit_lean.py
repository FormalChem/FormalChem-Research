"""Export exact Gram data and replay the dyadic box partition in Lean."""

import argparse
from fractions import Fraction
import json
from pathlib import Path


def parse_cover(path):
    slabs, boxes = [], []
    small = None
    for line in path.read_text().splitlines():
        label, *hex_values = line.split()
        x = tuple(Fraction(float.fromhex(v)) for v in hex_values)
        if label == "tail":
            slabs.append((x[0], x[1], Fraction(0), x[2]))
        elif label == "box":
            boxes.append(x)
        elif label == "small" and small is None:
            small = x
        else:
            raise ValueError(f"Unexpected cover row: {line}")
    if small is None:
        raise ValueError("Missing small-theta region.")
    return small, sorted(slabs), boxes


def partition(region, boxes):
    if boxes == [region]:
        return [0]
    for dimension, code in ((0, 1), (2, 2)):
        mid = (region[dimension]+region[dimension+1])/2
        lo = [b for b in boxes if b[dimension+1]<=mid]
        hi = [b for b in boxes if b[dimension]>=mid]
        if len(lo)+len(hi) != len(boxes) or not lo or not hi:
            continue
        left, right = list(region), list(region)
        left[dimension+1] = mid
        right[dimension] = mid
        return [code, *partition(tuple(left), lo), *partition(tuple(right), hi)]
    raise ValueError(f"Uncovered box {region}")


def replay_program(slabs, boxes):
    used = set()
    result = []
    for s in slabs:
        region = [b for b in boxes if s[0]<=b[0] and b[1]<=s[1] and s[2]<=b[2] and b[3]<=s[3]]
        assert all(b not in used for b in region)
        used.update(region)
        result.append(partition(s, region))
    if len(used) != len(boxes):
        raise ValueError("An accepted box lies outside the slabs or is duplicated.")
    return result


def rat(x):
    return str(x.numerator) if x.denominator == 1 else f"({x.numerator} / {x.denominator})"


def list_expr(items, per_line=14):
    items = list(items)
    rows = [", ".join(items[i:i+per_line]) for i in range(0, len(items), per_line)]
    return "[\n  " + ",\n  ".join(rows) + "\n]"


HEADER = """import Init.Data.Rat

namespace GaussianMellinCompact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Rect where
  tl : Rat
  th : Rat
  ul : Rat
  uh : Rat

def Rect.bisect (r : Rect) (axis : Nat) : Rect × Rect :=
  if axis = 1 then
    let middle := (r.tl + r.th) / 2
    ({ r with th := middle }, { r with tl := middle })
  else
    let middle := (r.ul + r.uh) / 2
    ({ r with uh := middle }, { r with ul := middle })

-- Prefix binary trees. 0 accepts a leaf and 1/2 split theta/u at the exact midpoint.
def readTree : Nat → Rect → List Nat → Option (Nat × List Nat)
  | 0, _, _ => none
  | _ + 1, r, 0 :: rest =>
    if r.tl < r.th ∧ r.ul < r.uh then some (1, rest) else none
  | fuel + 1, r, a :: rest =>
    if a = 1 ∨ a = 2 then do
      let (left, right) := r.bisect a
      let (nl, tail) ← readTree fuel left rest
      let (nr, tail) ← readTree fuel right tail
      pure (nl + nr, tail)
    else none
  | _ + 1, _, [] => none

structure Slab where
  tl : Rat
  th : Rat
  endU : Rat
  tree : List Nat

def replaySlabs : Rat → List Slab → Option Nat
  | a, [] => if a = 1 then some 0 else none
  | a, s :: tail =>
    if s.tl = a ∧ a < s.th ∧ 0 < s.endU then do
      let (boxes, rest) ← readTree 64 ⟨a, s.th, 0, s.endU⟩ s.tree
      if rest.isEmpty then
        pure (boxes + (← replaySlabs s.th tail))
      else none
    else none

def intervalCost (x y a b : Rat) : Rat :=
  (y - x) * (a * (2*x + y) + b * (x + 2*y)) / 6

def radialCost : List (Rat × Rat) → Rat
  | (x, a) :: (y, b) :: rest => intervalCost x y a b + radialCost ((y, b) :: rest)
  | _ => 0
"""


def emit(cert, cover, output):
    small, slabs, boxes = parse_cover(cover)
    trees = replay_program(slabs, boxes)
    d = cert["denominator"]
    file = [HEADER]
    file.append(f"def alpha : Rat := {rat(Fraction(cert['alpha'], d))}")
    file.append("def radial : List (Rat × Rat) := "+list_expr(
        (f"({rat(Fraction(k,d))}, {rat(Fraction(h,d))})" for k, h in zip(cert["knots"], cert["h"])), 4))
    file.append("""structure GramBlock where
  widths : List Rat
  orders : List Nat
  rows : List (List Rat)""")
    widths = sorted({w for block in cert["blocks"] for w in block["widths"]})
    file.append("def widths : List Rat := "+list_expr(rat(Fraction(w,d)) for w in widths))
    def block_expr(block):
        widths = list_expr((rat(Fraction(w,d)) for w in block["widths"]), 8)
        orders = list_expr((str(m) for m in block["orders"]), 16)
        rows = list_expr((list_expr((rat(Fraction(x,d)) for x in row), 8)
                          for row in block["factors"]), 1)
        return f"⟨{widths}, {orders}, {rows}⟩"
    file.append("def blocks : List GramBlock := "+list_expr(map(block_expr,cert["blocks"]),1))
    file.append("def gramRows : List (List Rat) := blocks.flatMap GramBlock.rows")
    file.append("""def blockShape (b : GramBlock) : Bool :=
  b.widths.length == b.orders.length &&
  b.widths.all (fun w => decide (0 < w)) &&
  b.orders.all (fun m => decide (m ≤ 5)) &&
  b.rows.all (fun r => r.length == b.widths.length)""")
    for j, ((a,b,_,u), tree) in enumerate(zip(slabs,trees)):
        file.append(f"def slab{j} : Slab := ⟨{rat(a)}, {rat(b)}, {rat(u)}, "
                    +list_expr(map(str,tree), 32)+"⟩")
    file.append("def slabs : List Slab := "+list_expr(f"slab{j}" for j in range(len(slabs))))
    file.append(f"def thetaSmall : Rat := {rat(small[0])}")
    file.append(f"def smallThetaEndU : Rat := {rat(small[1])}")
    h = [Fraction(v,d) for v in cert["h"]]
    k = [Fraction(v,d) for v in cert["knots"]]
    radial = sum((y-x)*(a*(2*x+y)+b*(x+2*y))/6
                 for x,y,a,b in zip(k,k[1:],h,h[1:]))
    c = Fraction(cert["alpha"], d)+Fraction(1420, 113)*radial
    file.append(f"theorem exactObjective : alpha + (1420/113) * radialCost radial = {rat(c)} := by decide +kernel")
    file.append(f"theorem coverCount : replaySlabs thetaSmall slabs = some {len(boxes)} := by decide +kernel")
    file.append("""theorem compactSizes : widths.length ≤ 8 ∧ gramRows.length ≤ 10 ∧ radial.length ≤ 50 :=
  by decide +kernel

theorem gramDimensions : (blocks.all blockShape) = true := by decide +kernel

#print axioms exactObjective
#print axioms coverCount
#print axioms compactSizes
#print axioms gramDimensions

end GaussianMellinCompact
""")
    output.write_text("\n\n".join(file)+"\n")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path)
    p.add_argument("cover",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    emit(json.loads(a.certificate.read_text()),a.cover,a.output)


if __name__=="__main__":
    main()
