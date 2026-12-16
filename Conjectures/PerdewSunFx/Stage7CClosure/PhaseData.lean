import Stage7CClosure.PhaseCheck
import Stage7CClosure.FactoredKernel

namespace Stage7C.Phase

/-- The four rational line parameters serve both the exact profile checks
and the rounded nodal calculation. -/
structure Data where
  lo : Nat
  cell : Cell
  sd : Rat
  yd : Rat
  ss : Rat
  ys : Rat
  controls : Array Nat

def ofRat (r : Rat) := rat r.num r.den

def Data.panel (w : Data) : Panel :=
  ⟨w.lo,w.cell.hi,w.cell.negTop,⟨ofRat w.sd,ofRat w.yd,ofRat w.ss,ofRat w.ys⟩,w.controls⟩

def price0 (b m c : Rat) :=
  decide (c ≤ 51547063337317 / 140737488355328) && decide (b ≤ 1024) &&
    segments.all (Factored.checkSegment 0 b m c)

def priceCheck (b : Nat) (d : Data) :=
  let u := (d.cell.hi:Rat) / 2^17
  price0 u d.sd d.yd && price0 ((b:Rat)/2^31*u) d.ss d.ys

end Stage7C.Phase
