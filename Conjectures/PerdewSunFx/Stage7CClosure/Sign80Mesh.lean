import Stage7CClosure.PhaseCheck

namespace Stage7C.Sign80.Lobatto
open Phase
set_option exponentiation.threshold 8192

def unitNode (m i : Nat) := (one.add (cosBox ((circle.scale i).down m))).down 2

def regular (a b : Box) (m i : Nat) := a.add (mul (b.sub a) (unitNode m i))

def product (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (product f n) (f n)

def exceptAt (i : Nat) (f : Nat → Nat) (j : Nat) := if i == j then 1 else f j

def sep (m i j : Nat) :=
  let d := (unitNode m i).sub (unitNode m j)
  max d.lo.toNat (-d.hi).toNat

def den (m i : Nat) := product (exceptAt i (sep m i)) (m+1)

def segment (k : Nat) : Box := ⟨↑(k*2^248 : Nat),↑((k+1)*2^248 : Nat)⟩
def dist (m k j : Nat) := ((segment k).sub (unitNode m j)).radius

def ratio (m k i : Nat) :=
  product (exceptAt i (dist m k)) (m+1) * 256 / den m i + 1

def onSegment (m k : Nat) :=
  Nat.ble (product (dist m k) (m+1) * 4^(m+1)) (5 * unit^(m+1)) &&
    Nat.ble (total (ratio m k) (m+1)) (4 * 256)

def validMesh (m : Nat) :=
  decide (0 < m) && each (fun i => decide (0 < den m i)) (m+1) &&
    each (onSegment m) 256

end Stage7C.Sign80.Lobatto
