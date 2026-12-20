import PerdewSunSchurPSD.M1MellinAPI

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunSchurPSD6

open Complex

/-- The complex Mellin phasor `t^{iω} = exp(i ω log t)`, defined by the real exponential
function (Mathlib 4.34.1 has no `Complex.cpow_def_of_pos`). -/
def phase (ω t : ℝ) : ℂ := Complex.exp ((ω * Real.log t : ℝ) * Complex.I)

theorem phase_zero (t : ℝ) : phase 0 t = 1 := by
  simp [phase]

theorem phase_eq_cos_add_sin (ω t : ℝ) :
    phase ω t = (Real.cos (ω * Real.log t) : ℂ) + (Real.sin (ω * Real.log t) : ℂ) * Complex.I := by
  unfold phase
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem phase_re (ω t R J : ℝ) :
    (phase ω t * ((R : ℂ) + (J : ℂ) * Complex.I)).re
      = R * Real.cos (ω * Real.log t) - J * Real.sin (ω * Real.log t) := by
  rw [phase_eq_cos_add_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero]
  ring

theorem phase_im (ω t R J : ℝ) :
    (phase ω t * ((R : ℂ) + (J : ℂ) * Complex.I)).im
      = R * Real.sin (ω * Real.log t) + J * Real.cos (ω * Real.log t) := by
  rw [phase_eq_cos_add_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero]
  ring

theorem phase_mul (ω : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phase ω (a * b) = phase ω a * phase ω b := by
  unfold phase
  rw [Real.log_mul ha.ne' hb.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_reciprocal (ω : ℝ) {t : ℝ} (_ht : 0 < t) :
    phase ω t⁻¹ = starRingEnd ℂ (phase ω t) := by
  rw [phase_eq_cos_add_sin, phase_eq_cos_add_sin, Real.log_inv, mul_neg, Real.cos_neg,
    Real.sin_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem phase_norm (ω t : ℝ) : ‖phase ω t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem phase_unit (ω t : ℝ) : phase ω t ≠ 0 := by
  intro h
  have := phase_norm ω t
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Gaussian-mode complex weight: the `exp(-β (log t)²)` envelope attached to a real
modulation mode, kept phase-free. -/
def gaussModeComplex (β : ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-β * (Real.log t) ^ 2) : ℂ) * z

theorem gaussModeComplex_norm (β : ℝ) (_hβ : 0 ≤ β) (t : ℝ) (z : ℂ) :
    ‖gaussModeComplex β t z‖ = Real.exp (-β * (Real.log t) ^ 2) * ‖z‖ := by
  unfold gaussModeComplex
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem gaussModeComplex_le_one (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) :
    Real.exp (-β * (Real.log t) ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (sq_nonneg _)

theorem gaussModeComplex_norm_le (β : ℝ) (hβ : 0 ≤ β) (t : ℝ) (z : ℂ) :
    ‖gaussModeComplex β t z‖ ≤ ‖z‖ := by
  rw [gaussModeComplex_norm β hβ]
  exact mul_le_of_le_one_left (norm_nonneg _) (gaussModeComplex_le_one β hβ t)

end PerdewSunSchurPSD6
