module

public import FormalChem.Foundations.SchurComplement
public import FormalChem.Foundations.SylvesterInertia

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.Foundations SchurComplement SylvesterInertia Matrix
open scoped Matrix

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]

/-- Check a real block witness using an explicit inverse and a rectangular factor
of the residual. The trailing block need not be invertible. -/
theorem schur_factor {k : Type} [Fintype k] (A X : Matrix m m ℝ)
    (B : Matrix m n ℝ) (D : Matrix n n ℝ) (R : Matrix k n ℝ)
    (ha : A.PosSemidef) (hi : A * X = 1) (hd : D = Bᵀ * X * B + Rᵀ * R) :
    (fromBlocks A B Bᵀ D).PosSemidef := by
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_det_of_right_inverse hi)
  rw [block_posSemidef_iff _ _ _ _ hu]
  refine ⟨by simp, ha, ?_⟩
  rw [schur, hd, Matrix.inv_eq_right_inv hi, add_sub_cancel_left]
  simpa using Matrix.posSemidef_conjTranspose_mul_self R

/-- The negative index of a Gram factorization vanishes under any
invertible change of channel basis. -/
theorem gram_inertia (P : Matrix m m ℝ) (hu : IsUnit P) :
    inertia (Pᵀ * P) = signCounts (fun _ : m => (1 : ℝ)) := by
  simpa using (inertia_congruence (diagonal (fun _ : m => (1 : ℝ))) hu).trans
    (inertia_diagonal _)

end FormalChemResearch.PerdewSunFx
