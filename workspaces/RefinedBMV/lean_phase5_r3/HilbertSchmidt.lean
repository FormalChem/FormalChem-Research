import Interfaces

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RefinedBMV.Phase5R3
open Matrix Finset
noncomputable section
variable {d : ℕ}

section
open scoped Matrix.Norms.Frobenius

def hs (A : Mat d) := ‖A‖

theorem hs_nonneg (A : Mat d) : 0 ≤ hs A := norm_nonneg _
theorem hs_add (A B : Mat d) : hs (A+B) ≤ hs A + hs B := norm_add_le _ _
theorem hs_star (A : Mat d) : hs Aᴴ = hs A := Matrix.frobenius_norm_conjTranspose A
theorem hs_neg (A : Mat d) : hs (-A) = hs A := norm_neg _
theorem hs_eq (A : Mat d) : hs A = Real.sqrt (∑ i, ∑ j, ‖A i j‖^2) := by
  simp [hs, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]

end

open scoped Matrix.Norms.L2Operator

theorem hs_sq (A : Mat d) : hs A ^ 2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [hs_eq, Real.sq_sqrt (by positivity)]

theorem hs_mul_left (A B : Mat d) : hs (A * B) ≤ ‖A‖ * hs B := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hs_nonneg _))
  rw [hs_sq, mul_pow, hs_sq, sum_comm, sum_comm (f := fun i j => ‖B i j‖^2), mul_sum]
  refine sum_le_sum fun j _ => ?_
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => B i j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

theorem hs_mul_right (A B : Mat d) : hs (A * B) ≤ hs A * ‖B‖ := by
  rw [← hs_star, Matrix.conjTranspose_mul, mul_comm (hs A)]
  simpa only [hs_star, Matrix.l2_opNorm_conjTranspose] using hs_mul_left Bᴴ Aᴴ

theorem trace_hs (A B : Mat d) : ‖(A * B).trace‖ ≤ hs A * hs B := by
  rw [Matrix.trace, hs_eq, hs_eq]
  refine (norm_sum_le _ _).trans ?_
  let f (p : Fin d × Fin d) := ‖A p.1 p.2‖
  let g (p : Fin d × Fin d) := ‖B p.2 p.1‖
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ f g
  simp only [Fintype.sum_prod_type, f, g] at hc
  rw [sum_comm (f := fun i j => ‖B j i‖ ^ 2)] at hc
  refine le_trans ?_ hc
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simpa only [norm_mul] using norm_sum_le univ (fun j => A i j * B j i)

end
end RefinedBMV.Phase5R3
