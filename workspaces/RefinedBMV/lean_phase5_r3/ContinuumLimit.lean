import BinomialShift
import ContinuumBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def finiteTerm (H B : Mat d) (m n k : ℕ) : ℝ :=
  sampleWeight n k * ((wordAvg k m (expDifference H n) B).re / k.factorial)

theorem finiteTerm_sum (H B : Mat d) (m : ℕ) (hn : 1 ≤ n) :
    ∑' k, finiteTerm H B m n k = (wordAvg n m (exp ((n : ℝ)⁻¹ • H)) B).re := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let X := exp ((n : ℝ)⁻¹ • H) - 1
  have h : exp ((n : ℝ)⁻¹ • H) = 1 + X := by simp [X]
  rw [tsum_eq_sum (s := range (n+1)), h, wordAvg_shift]
  · refine sum_congr rfl fun k _ => ?_
    have he := wordAvg_scale k m X B (n : ℝ) 1
    rw [one_smul, one_pow, one_mul] at he
    change sampleWeight n k * ((wordAvg k m ((n : ℝ) • X) B).re / k.factorial) = _
    rw [he, Complex.smul_re, smul_eq_mul, sampleWeight,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  · intro k hk
    have hnk : n < k := by simp at hk; omega
    simp [finiteTerm, sampleWeight, Nat.descFactorial_eq_zero_iff_lt.mpr hnk]

theorem finiteTerm_limit (H B : Mat d) (m k : ℕ) :
    Tendsto (fun n => finiteTerm H B m n k) atTop
      (𝓝 ((wordAvg k m H B).re / k.factorial)) := by
  have h := (wordAvg_continuous B k m).continuousAt.tendsto.comp (expDifference_limit H)
  simpa [finiteTerm, Function.comp_def] using
    (sampleWeight_limit k).mul ((Complex.continuous_re.continuousAt.tendsto.comp h).div_const
      (k.factorial : ℝ))

theorem finiteTerm_bound (H B : Mat d) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ k, ‖finiteTerm H B m n k‖ ≤
      d * ‖B‖^m * ((‖H‖+1)^k / k.factorial) := by
  have he := (expDifference_limit H).norm.eventually
    (gt_mem_nhds (show ‖H‖ < ‖H‖ + 1 by linarith))
  filter_upwards [he, eventually_gt_atTop 0] with n h hn
  intro k
  rw [finiteTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sampleWeight_nonneg n k)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sampleWeight_le_one _ _ hn)).trans ?_
  have he' := Complex.abs_re_le_norm (wordTerm (expDifference H n) B k m)
  rw [wordTerm, Complex.smul_re, smul_eq_mul, ← div_eq_inv_mul] at he'
  rw [Real.norm_eq_abs]
  refine he'.trans ((norm_wordTerm _ _ k m).trans ?_)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h.le k) (Nat.cast_nonneg _)) (by positivity)

theorem wordAvg_limit (m : ℕ) (H B : Mat d) :
    Tendsto (fun n : ℕ => (wordAvg n m (exp ((n : ℝ)⁻¹ • H)) B).re)
      atTop (𝓝 (coeff m H B)) := by
  rw [coeff_series]
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_exp_terms (‖H‖ + 1)).mul_left (d * ‖B‖^m))
    (finiteTerm_limit H B m) (finiteTerm_bound H B m)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact finiteTerm_sum H B m hn

theorem defect_limit (m : ℕ) (H B : Mat d) (hH : H.IsHermitian) :
    Tendsto (fun n : ℕ => defect n m (exp ((n : ℝ)⁻¹ • H)) B) atTop
      (𝓝 (continuousDefect m H B)) := by
  refine ((wordAvg_limit m H B).sub_const (((exp ((m : ℝ)⁻¹ • H) * B)^m).trace).re).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [defect, scaled_exp_rpow H hH hn m]

theorem localC_of_bounds (h : ∀ n : ℕ, 1 ≤ n → LocalBound d n m) : LocalC d m := by
  intro H B K c r hH hB hc
  refine ge_of_tendsto (defect_limit m H B hH) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact h n hn _ B K c r (exp_scaled_posDef H hH _) hB
    (by rwa [scaled_exp_log H hH hn])

end
end RefinedBMV.Phase5R3
