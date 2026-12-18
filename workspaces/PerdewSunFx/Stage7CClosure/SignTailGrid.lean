import Stage7CClosure.SignGrid
import Stage7CClosure.RefinedGrid

namespace Stage7C.Sign

/-- Above cut the Gaussian and screened decay estimates alone suffice.
Earlier radial chains may also certify individual cells below cut. -/
structure Region where
  plan : Signed.RowPlan
  cut : Nat
  times : List Nat
  localProof : Option (Proof plan)

def Region.check (r : Region) :=
  let s := r.plan.1.1.1
  decide (0 < s.left) && Dyad.timeCheck r.plan.1.2.gramBounds
    (s.left*2^321) (s.right*2^321) (Dyad.radial r.cut) (Dyad.radial (s.cutoff*2^17))
    0 0 r.times

theorem checked_cons {r : Region} {rs : List Region} (h : r.check = true)
    (hs : rs.all Region.check = true) : (r::rs).all Region.check = true := by
  rw [List.all_cons,h,hs]; rfl

end Stage7C.Sign
