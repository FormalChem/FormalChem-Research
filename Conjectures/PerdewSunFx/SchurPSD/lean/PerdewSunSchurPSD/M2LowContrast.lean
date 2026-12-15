import PerdewSunSchurPSD.M2ContrastRadial
import PerdewSunSchurPSD.SchurPSDL2Cost

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
noncomputable section

namespace PerdewSunSchurPSD

private theorem contrast_cube :
    27/4 * (9/13:ℝ)^2 * contrastB * (11678097/10000000) <
      (1174/1000 * diracConstant)^3 := by
  have hc : ((6 / Real.pi) ^ (1/3:ℝ)) ^ (3:ℕ) = 6 / Real.pi := by
    simpa [one_div] using Real.rpow_inv_natCast_pow (x := 6 / Real.pi)
      (by positivity) (by decide : 3 ≠ 0)
  have hπ : (3.14159265358979323847:ℝ) * (6 / Real.pi) ≥ 6 := by
    have he := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (show 0 ≤ 6/Real.pi by positivity)
    convert he using 1
    field_simp
  unfold contrastB diracConstant
  rw [mul_pow, mul_pow, hc]
  linarith only [hπ]

private theorem optimize_contrast (M I Q X : ℝ) (hm : 0 < M) (hi : 0 < I) (hq : 0 < Q)
    (hc : M^2 * Q ≤ (11678097/10000000:ℝ) * I^3)
    (h : ∀ s : ℝ, 0 < s → X ≤ 9/13*s*M + contrastB*Q/s^2) :
    X < 1174/1000 * diracConstant * I := by
  have hb : 0 < contrastB := by unfold contrastB; positivity
  let s := (2*contrastB*Q / (9/13*M))^(1/3:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hs3 : s^3 = 2*contrastB*Q / (9/13*M) := by
    simpa [s, one_div] using Real.rpow_inv_natCast_pow
      (x := 2*contrastB*Q / (9/13*M)) (by positivity) (by decide : 3 ≠ 0)
  have he : 9/13*s*M + contrastB*Q/s^2 = 3/2*(9/13)*s*M := by
    have heq := (eq_div_iff (by positivity : (9/13:ℝ)*M ≠ 0)).mp hs3
    field_simp
    linarith only [heq]
  apply ((h s hs).trans_eq he).trans_lt
  have hd : 0 < diracConstant := by unfold diracConstant; positivity
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  calc
    _ = 27/4 * (9/13:ℝ)^2 * contrastB * (M^2 * Q) := by
      rw [mul_pow, mul_pow, hs3]
      field_simp
      ring
    _ ≤ 27/4 * (9/13:ℝ)^2 * contrastB * (11678097/10000000 * I^3) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ < _ := by
      rw [← mul_assoc, mul_pow (1174/1000 * diracConstant)]
      exact mul_lt_mul_of_pos_right contrast_cube (by positivity)

variable {N : ℕ} (γ : FiniteRankRDM N)

private theorem contrast_cost
    (hi : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hq : Integrable fun x => density γ x ^ 2) (s : ℝ) (hs : 0 < s) :
    exchangeMagnitude γ ≤ 9/13*s*(∫ x, density γ x) +
      contrastB*(∫ x, density γ x ^ 2)/s^2 := by
  have h := schur_psd_l2_cost γ hi hq (α := (m2Alpha:ℝ)) (by norm_num [m2Alpha]) hs
    (sincMixture contrastSpectrum) (continuous_sincMixture _) _ (sincMixture_bound _)
    contrast_radial_integrable (schur_scaled_sinc_psd γ contrastSpectrum contrast_atoms_positive hs)
  rw [show (m2Alpha:ℝ) = 9/13 by norm_num [m2Alpha]] at h
  have hb := contrast_radial_cost
  rw [show (m2Alpha:ℝ) = 9/13 by norm_num [m2Alpha]] at hb
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (integral_nonneg fun x => sq_nonneg (density γ x))) (sq_nonneg s)))

/-- The strict Perdew–Sun inequality for the positive-moment, low-contrast class. -/
theorem m2_low_contrast_lt_ps
    (hi : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hq : Integrable fun x => density γ x ^ 2)
    (hm : 0 < ∫ x, density γ x)
    (hi₀ : 0 < ∫ x, density γ x ^ (4/3:ℝ))
    (hq₀ : 0 < ∫ x, density γ x ^ 2)
    (hc : (∫ x, density γ x)^2 * (∫ x, density γ x ^ 2) ≤
      (11678097/10000000:ℝ) * (∫ x, density γ x ^ (4/3:ℝ))^3) :
    exchangeMagnitude γ < (1174/1000:ℝ) * diracConstant * ∫ x, density γ x ^ (4/3:ℝ) :=
  optimize_contrast _ _ _ _ hm hi₀ hq₀ hc (contrast_cost γ hi hq)

/-- The same contrast condition also covers a density vanishing almost everywhere. -/
theorem m2_low_contrast_le_ps
    (hi : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hq : Integrable fun x => density γ x ^ 2)
    (hc : (∫ x, density γ x)^2 * (∫ x, density γ x ^ 2) ≤
      (11678097/10000000:ℝ) * (∫ x, density γ x ^ (4/3:ℝ))^3) :
    exchangeMagnitude γ ≤ (1174/1000:ℝ) * diracConstant * ∫ x, density γ x ^ (4/3:ℝ) := by
  have hn := density_nonneg γ
  have hi' (x : Space) : 0 ≤ density γ x ^ (4/3:ℝ) := Real.rpow_nonneg (hn x) _
  by_cases hz : density γ =ᵐ[volume] 0
  · have hm := (integral_eq_zero_iff_of_nonneg hn (density_integrable γ)).2 hz
    have hq' : (∫ x, density γ x ^ 2) = 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (density γ x)) hq).2
      filter_upwards [hz] with x hx
      simp [show density γ x = 0 from hx]
    have h := contrast_cost γ hi hq 1 (by norm_num)
    rw [hm, hq', mul_zero, mul_zero, zero_div, add_zero] at h
    exact h.trans (mul_nonneg (by unfold diracConstant; positivity) (integral_nonneg hi'))
  have hm := (integral_nonneg hn).lt_of_ne (Ne.symm (mt
    (integral_eq_zero_iff_of_nonneg hn (density_integrable γ)).mp hz))
  have hq' : 0 < ∫ x, density γ x ^ 2 := by
    apply (integral_nonneg fun x => sq_nonneg (density γ x)).lt_of_ne
    intro h
    apply hz
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (density γ x)) hq).mp h.symm] with x hx
    exact sq_eq_zero_iff.mp hx
  have hi₀ : 0 < ∫ x, density γ x ^ (4/3:ℝ) := by
    by_contra! h
    have hz' := le_antisymm h (integral_nonneg hi')
    rw [hz', zero_pow (by decide : 3 ≠ 0), mul_zero] at hc
    exact (mul_pos (pow_pos hm 2) hq').not_ge hc
  exact (m2_low_contrast_lt_ps γ hi hq hm hi₀ hq' hc).le

end PerdewSunSchurPSD
