import PerdewSunSchurPSD6.S6ComplexSchur

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunSchurPSD6

open MeasureTheory
open scoped BigOperators

/-- **AM–GM exchange-hole bound.**  With the heat-kernel normalisation of
`M1ContactBridge.lean:1056–1103`, the exchange hole obeys `P(x,y) ≤ a³b³` with `a = ρ(x)^{1/3}`,
`b = ρ(y)^{1/3}`, hence `P(x,y)/(a b) ≤ a²b² ≤ (a⁴ + b⁴)/2`. -/
theorem contact_amgm_hole {P a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hP : P ≤ a ^ 3 * b ^ 3) :
    P / (a * b) ≤ (a ^ 4 + b ^ 4) / 2 := by
  have hab : 0 < a * b := mul_pos ha hb
  have h2 : a ^ 3 * b ^ 3 / (a * b) = a ^ 2 * b ^ 2 := by field_simp
  have h3 : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc P / (a * b) ≤ a ^ 3 * b ^ 3 / (a * b) := div_le_div_of_nonneg_right hP hab.le
    _ = a ^ 2 * b ^ 2 := h2
    _ ≤ (a ^ 4 + b ^ 4) / 2 := h3

/-- Heat kernel with unit mass: `(4πb)^{-3/2} exp(-‖x‖²/(4b))`. -/
def heatKernel (b : ℝ) (x : PerdewSunSchurPSD.Space) : ℝ :=
  Real.exp (-(1 / (4 * b)) * ‖x‖ ^ 2) / (4 * Real.pi * b) ^ (3 / 2 : ℝ)

/-- **Unit heat-kernel mass** `∫ heat = 1`: the three-dimensional Gaussian normalisation. -/
theorem heat_mass {b : ℝ} (hb : 0 < b) :
    ∫ x : PerdewSunSchurPSD.Space, heatKernel b x = 1 := by
  have hb4 : 0 < 4 * b := by positivity
  have hfun : (fun x : PerdewSunSchurPSD.Space => heatKernel b x)
      = fun x => Real.exp (-(1 / (4 * b)) * ‖x‖ ^ 2) * ((4 * Real.pi * b) ^ (3 / 2 : ℝ))⁻¹ := by
    funext x
    simp [heatKernel, div_eq_mul_inv]
  rw [hfun, integral_mul_const,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := PerdewSunSchurPSD.Space)
      (b := 1 / (4 * b)) (by positivity)]
  rw [show Real.pi / (1 / (4 * b)) = 4 * Real.pi * b from by field_simp]
  have hfr : ((Module.finrank ℝ PerdewSunSchurPSD.Space : ℕ) : ℝ) = 3 := by simp
  rw [hfr]
  norm_num
  exact mul_inv_cancel₀ (by positivity)

/-- Truncation sets are monotone in the truncation radius. -/
theorem cut_inclusion {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) {m n : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) :
    PerdewSunSchurPSD.mellinTruncation γ m ⊆ PerdewSunSchurPSD.mellinTruncation γ n := by
  intro x hx
  unfold PerdewSunSchurPSD.mellinTruncation at hx ⊢
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨le_trans h1 hmn, le_trans (one_div_le_one_div_of_le hm hmn) h2, le_trans h3 hmn⟩

end PerdewSunSchurPSD6
