import Conjectures.CoupledCluster.CCBeH2ActiveBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open CCIntervalNorm CCBeH2N2TensorCert
open CCBeH2ActiveBridge (pre)
open Matrix

noncomputable section

variable {n k : ℕ}

/-- Only the distinct ordered input tuples with nonzero columns are stored. -/
def scatter (s : Fin n → Fin k → Fin 6) (M : RMat 6 n) : RMat 6 (6^k) :=
  fun i => Function.extend (fun j => finFunctionFinEquiv (s j)) (M i) (fun _ => 0)

def realize (s : Fin n → Fin k → Fin 6) (M : RMat 6 n) : Deriv 6 k :=
  tensorMap (scatter s M)

variable {s : Fin n → Fin k → Fin 6}

private theorem scatter_sum (hs : Function.Injective s) (M : RMat 6 n) (i : Fin 6)
    (f : Fin (6^k) → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    ∑ j, f j (scatter s M i j) = ∑ j, f (finFunctionFinEquiv (s j)) (M i j) := by
  classical
  have hi : Function.Injective (fun j => finFunctionFinEquiv (s j)) :=
    finFunctionFinEquiv.injective.comp hs
  unfold scatter
  symm
  refine Fintype.sum_of_injective (fun j => finFunctionFinEquiv (s j)) hi _ _ ?_ ?_
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj, hf]
  · intro j
    rw [hi.extend_apply]

theorem contraction (hs : Function.Injective s) (M : RMat 6 n) (x : Fin k → E 6)
    (i : Fin 6) :
    realize s M x i = ∑ j, M i j * ∏ a, x a (s j a) := by
  rw [realize,tensorMap_apply]
  simpa only [Equiv.symm_apply_apply] using scatter_sum hs M i
    (fun j r => r * ∏ a, x a (finFunctionFinEquiv.symm j a)) (by simp)

def SquareBound (M : RMat 6 n) (b : ℝ) := 0 ≤ b ∧ ∑ i, ∑ j, M i j ^ 2 ≤ b^2

theorem SquareBound.op {M : RMat 6 n} {b : ℝ} (h : SquareBound M b) :
    ‖matCLM M‖ ≤ b := opNorm_le_of_sum_sq M h.1 h.2

theorem SquareBound.col {M : RMat 6 1} {b : ℝ} (h : SquareBound M b) :
    ‖column M‖ ≤ b := by
  apply le_of_pow_le_pow_left₀ two_ne_zero h.1
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [column, WithLp.ofLp_toLp, Fin.sum_univ_one] using h.2

private theorem projected (hs : Function.Injective s) (M : RMat 6 n) (P : RMat 6 6)
    (x : Fin k → E 6) : matCLM P (realize s M x) = realize s (P*M) x := by
  ext i
  change ∑ j, P i j * realize s M x j = _
  simp only [contraction hs, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {A P : RMat 6 6} {δ b : ℝ} {e : E 6 ≃L[ℝ] E 6}

theorem inverse_le (he : e.toContinuousLinearMap = matCLM A)
    (hd : ‖matCLM (1-P*A)‖ ≤ δ) (x : E 6) :
    (1-δ)*‖e.symm x‖ ≤ ‖matCLM P x‖ := by
  have hr : matCLM (1-P*A) (e.symm x) = e.symm x - matCLM P x := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1-P*A) _ = _
    rw [map_sub,map_one,map_mul]
    change e.symm x - matCLM P (matCLM A (e.symm x)) = _
    rw [← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  have hi := ((matCLM (1-P*A)).le_opNorm (e.symm x)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [hr] at hi
  linarith [norm_le_norm_sub_add (e.symm x) (matCLM P x)]

theorem derivative_bound (hs : Function.Injective s) (M : RMat 6 n)
    (he : e.toContinuousLinearMap = matCLM A) (hd : ‖matCLM (1-P*A)‖ ≤ δ)
    (hδ : δ < 1) (hb : 0 ≤ b) (h : SquareBound (P*M) ((1-δ)*b)) :
    ‖pre e (realize s M)‖ ≤ b := by
  have hn : ‖realize s (P*M)‖ ≤ (1-δ)*b := by
    apply (norm_tensorMap_le _).trans
    refine opNorm_le_of_sum_sq _ h.1 ?_
    have eq (i : Fin 6) := scatter_sum hs (P*M) i (fun _ r => r^2) (by simp)
    simp_rw [eq]
    exact h.2
  apply ContinuousMultilinearMap.opNorm_le_bound hb
  intro x
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hδ)
  change (1-δ)*‖e.symm (realize s M x)‖ ≤ _
  apply (inverse_le he hd _).trans
  rw [projected hs, ← mul_assoc]
  exact ((realize s (P*M)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hn (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end
end W4_CoupledCluster.CCBeH2ContinuousBranch
