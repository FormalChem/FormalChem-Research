import BoxSeedRows

namespace RefinedBMV.AllNCubic.Interior

def BoxSeedLayout.roundedCells (c : BoxSeedLayout) (ins outs : Array ℤ) (k l : ℕ) (m : Bool) : Prop :=
  ∀ j : Fin (c.degree+1),
    let v:=ins[j.val]?.getD 0
    c.round (if m then (-1)^j.val*v else v) k l j.val = outs[j.val]?.getD 0

instance (c : BoxSeedLayout) (ins outs : Array ℤ) (k l : ℕ) (m : Bool) :
    Decidable (c.roundedCells ins outs k l m) := by
  unfold BoxSeedLayout.roundedCells; infer_instance

end RefinedBMV.AllNCubic.Interior
