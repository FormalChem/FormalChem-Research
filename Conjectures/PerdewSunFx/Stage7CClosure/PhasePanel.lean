import Stage7CClosure.PhaseChunks
import Stage7CClosure.PhaseData

namespace Stage7C.Phase.Vector

def price (a b m c : Rat) :=
  decide (0 < a) && decide (b ≤ 1024) && segments.all (Factored.checkSegment a b m c)

def lines (a b : Nat) (d : Data) :=
  let c := (d.lo:Rat)/2^17
  let e := (d.cell.hi:Rat)/2^17
  price c e d.sd d.yd && price ((a:Rat)/2^31*c) ((b:Rat)/2^31*e) d.ss d.ys

theorem seventeen {f : Nat → Bool}
    (h0 : each (fun j => f (0+j)) 4 = true)
    (h4 : each (fun j => f (4+j)) 4 = true)
    (h8 : each (fun j => f (8+j)) 4 = true)
    (h12 : each (fun j => f (12+j)) 4 = true)
    (h16 : f 16 = true) : each f 17 = true :=
  Bool.and_eq_true_iff.mpr ⟨extend 12 (extend 8 (extend 4 (extend 0 rfl h0) h4) h8) h12,h16⟩

macro "check_panel " n:ident " with " f:ident p:ident i:num : command =>
  `(theorem $n : each (pointCheck $f (Data.panel $p) $i) 17 = true :=
      seventeen (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))

end Stage7C.Phase.Vector
