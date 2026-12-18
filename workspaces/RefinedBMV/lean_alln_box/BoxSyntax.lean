import Mathlib.Data.Rat.Defs

namespace RefinedBMV.AllNCubic.Interior

/-- Expressions in the two gap functions and exponentials with affine rates in ε. -/
inductive BoxExpr where
  | scalar (c : ℚ)
  | epsilon
  | betaGap
  | qGap
  | expRate (b s q t : ℚ)
  | add (a b : BoxExpr)
  | sub (a b : BoxExpr)
  | mul (a b : BoxExpr)

namespace BoxExpr

instance : Add BoxExpr := ⟨.add⟩
instance : Sub BoxExpr := ⟨.sub⟩
instance : Mul BoxExpr := ⟨.mul⟩
instance (n : Nat) : OfNat BoxExpr n := ⟨.scalar n⟩
instance : Neg BoxExpr := ⟨fun a => 0 - a⟩

end BoxExpr

end RefinedBMV.AllNCubic.Interior
