module

public import Mathlib

public section
namespace FormalChemResearch.RefinedBMV
open Filter NormedSpace
open scoped Topology
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem power_error {a b : R} {r : ℝ} (hr : 1 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (n : ℕ) : ‖a^n-b^n‖ ≤ n*‖a-b‖*r^n := by
  have h0 : 0 ≤ r := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖(a^n-b^n)*a+b^n*(a-b)‖ := by rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel_nf
      _ ≤ n*‖a-b‖*r^n*r+r^n*‖a-b‖ := by
        refine norm_add_le_of_le ((norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) ?_))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hb _)) (norm_nonneg _)))
        positivity
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg h0 n) (norm_nonneg (a-b)))
          (sub_nonneg.mpr hr)]

omit [NormOneClass R] [CompleteSpace R] in
private theorem scaled_step {f : ℝ → R} {x : R} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - 1)) atTop (𝓝 x) := by
  simpa [Function.comp_def,h] using hf.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

omit [CompleteSpace R] in
private theorem step_norm {f : ℝ → R} {x : R} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (n:ℝ)⁻¹‖ ≤ 1 + (‖x‖+1)/n := by
  filter_upwards [(scaled_step hf h).norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
    eventually_gt_atTop 0] with n hn hn'
  rw [norm_smul,Real.norm_natCast] at hn
  have e := (le_div_iff₀' (show 0 < (n:ℝ) by positivity)).mpr hn.le
  simpa using (norm_add_le_of_le (norm_one (α := R)).le e :
    ‖1+(f (n:ℝ)⁻¹-1)‖ ≤ 1 + (‖x‖+1)/n)

/-- Euler's product limit in a possibly noncommutative Banach algebra. -/
theorem euler_product {f : ℝ → R} {x : R} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    Tendsto (fun n : ℕ => f (n:ℝ)⁻¹ ^ n) atTop (𝓝 (exp x)) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let g : ℝ → R := fun t => exp (t • x)
  have hg : HasDerivAt g x 0 := by simpa [g] using hasDerivAt_exp_smul_const x (0:ℝ)
  have eg : g 0 = 1 := by simp [g]
  have diff := ((scaled_step hf h).sub (scaled_step hg eg)).norm
  simp only [sub_self,norm_zero,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_natCast] at diff
  have hlim := diff.mul (Real.tendsto_one_add_div_pow_exp (‖x‖+1))
  rw [zero_mul] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [step_norm hf h,step_norm hg eg,eventually_gt_atTop 0] with n hn hn' np
  have e : g (n:ℝ)⁻¹ ^ n = exp x := by
    unfold g
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_inv_cancel₀ (by positivity),one_smul]
  rw [← e]
  exact power_error (le_add_of_nonneg_right (by positivity)) hn hn' n

end FormalChemResearch.RefinedBMV
