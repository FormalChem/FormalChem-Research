import SweepCorrectness

/-! # Small examples of the exact coefficient recurrence -/

namespace RefinedBMV.Phase5R5.Smoke

open RefinedBMV.Phase5R5

/-- A single-cell column with nonnegative coefficients is accepted. -/
theorem sweep_true : sweep 1 [⟨0, 0, [1, 2]⟩] = true := by decide

/-- A column whose achieved pivot has a negative coefficient is rejected. -/
theorem sweep_false : sweep 1 [⟨0, 0, [-1, 2]⟩] = false := by decide

/-- Pointwise column summation. -/
theorem zsum_pair : zsum [⟨0, 0, [1, 2]⟩, ⟨1, 0, [3, 4]⟩] = [4, 6] := by decide

/-- One affine advance with `s = 1`, `o = 0`. -/
theorem adv_pair : adv 1 0 [1, 2] 0 = [1, 3, 2] := by decide

/-- The advance preserves the Horner value of the affine factor:
`(1 + X)·(1 + 2X) = 1 + 3X + 2X²`. -/
theorem adv_pair_eval (X : ℝ) :
    polyVal X (adv 1 0 [1, 2] 0) = (1 + X) * polyVal X [1, 2] := by
  rw [polyVal_adv]
  push_cast
  ring

/-- End to end: an accepted sweep yields a nonnegative polynomial on `M ≥ 0`. -/
theorem accepted_is_nonneg (z : List ℤ) (hz : z ∈ trace 1 [⟨0, 0, [1, 2]⟩])
    (M : ℝ) (hM : 0 ≤ M) : 0 ≤ polyVal M z :=
  row_sign sweep_true z hz M hM

/-- The concrete pivot attained by the accepted sweep is nonnegative. -/
theorem pivot_value_nonneg (M : ℝ) (hM : 0 ≤ M) :
    0 ≤ polyVal M (zsum [⟨0, 0, [1, 2]⟩]) := by
  have hz : zsum [⟨0, 0, [1, 2]⟩] ∈ trace 1 [⟨0, 0, [1, 2]⟩] := by
    simp [trace]
  exact row_sign sweep_true _ hz M hM

#print axioms sweep_true
#print axioms sweep_false
#print axioms adv_pair_eval
#print axioms pivot_value_nonneg

end RefinedBMV.Phase5R5.Smoke
