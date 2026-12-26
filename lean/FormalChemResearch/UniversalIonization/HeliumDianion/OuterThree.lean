module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

open scoped RealInnerProductSpace

private theorem pair_polynomial (u z : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hz₁ : z ≤ 1) :
    (7 / 6 + u * z / 3) * (7 / 4 - u ^ 2 * (1 + z) / 2) ≤
      3 * (1 - u ^ 2 / 2) := by
  have hz : 0 ≤ u * (1 - z) := mul_nonneg hu₀ (sub_nonneg.mpr hz₁)
  have hbase : 0 ≤ 23 + 23 * u + u ^ 2 - 14 * u * z := by
    nlinarith only [hz, hu₀, sq_nonneg u]
  have hsum : 0 ≤ u ^ 3 * (2 * z + 1) ^ 2 +
      (1 - u) * (23 + 23 * u + u ^ 2 - 14 * u * z) :=
    add_nonneg (mul_nonneg (pow_nonneg hu₀ _) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hu₁) hbase)
  nlinarith only [hsum]

private theorem pair_scaled (u z w : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hz₀ : -1 ≤ z) (hz₁ : z ≤ 1) (hw : w ^ 2 = 1 - u ^ 2 * (1 + z) / 2) :
    (7 / 6 + u * z / 3) * w ≤ Real.sqrt 3 * (1 - u ^ 2 / 2) := by
  have h₃ : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ 7 / 6 + u * z / 3 := by
    have hh := mul_nonneg hu₀ (show 0 ≤ 1 + z by linarith)
    nlinarith only [hh, hu₁]
  have htan : Real.sqrt 3 * w ≤ 7 / 4 - u ^ 2 * (1 + z) / 2 := by
    nlinarith only [sq_nonneg (w - Real.sqrt 3 / 2), hsq, hw]
  apply le_of_mul_le_mul_left _ h₃
  calc
    Real.sqrt 3 * ((7 / 6 + u * z / 3) * w) =
        (7 / 6 + u * z / 3) * (Real.sqrt 3 * w) := by ring
    _ ≤ (7 / 6 + u * z / 3) * (7 / 4 - u ^ 2 * (1 + z) / 2) :=
      mul_le_mul_of_nonneg_left htan hpos
    _ ≤ 3 * (1 - u ^ 2 / 2) := pair_polynomial u z hu₀ hu₁ hz₁
    _ = Real.sqrt 3 * (Real.sqrt 3 * (1 - u ^ 2 / 2)) := by
      rw [← mul_assoc, ← pow_two, hsq]

private theorem pair_unscaled (r s d z : ℝ) (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (hz₀ : -1 ≤ z) (hz₁ : z ≤ 1) (hdist : d ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * z) :
    (7 / 6 * (r + s) + (2 / 3) * (Real.sqrt r * Real.sqrt s) * z) / Real.sqrt 3 ≤
      (r ^ 2 + s ^ 2) / d := by
  have hrs : 0 < r + s := add_pos hr hs
  have h₃ : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  let u := 2 * (Real.sqrt r * Real.sqrt s) / (r + s)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := by
    apply (div_le_iff₀ hrs).2
    nlinarith only [sq_nonneg (Real.sqrt r - Real.sqrt s), hsr, hss]
  have hp : (Real.sqrt r * Real.sqrt s) ^ 2 = r * s := by
    rw [mul_pow, hsr, hss]
  have hu : u ^ 2 * (r + s) ^ 2 = 4 * (r * s) := by
    dsimp [u]
    rw [div_pow, mul_pow, hp]
    field_simp
    norm_num
  have hdist' : (d / (r + s)) ^ 2 = 1 - u ^ 2 * (1 + z) / 2 := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hrs.ne')).2
    rw [hdist]
    linear_combination ((1 + z) / 2) * hu
  have hb := pair_scaled u z (d / (r + s)) hu₀ hu₁ hz₀ hz₁ hdist'
  apply (le_div_iff₀ hd).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ h₃).2
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg (r + s))
  have hu' : u * (r + s) = 2 * (Real.sqrt r * Real.sqrt s) := by
    dsimp [u]
    field_simp
  have hd' : d / (r + s) * (r + s) = d := div_mul_cancel₀ d hrs.ne'
  calc
    _ = (7 / 6 + u * z / 3) * (d / (r + s)) * (r + s) ^ 2 := by
      rw [show (7 / 6 + u * z / 3) * (d / (r + s)) * (r + s) ^ 2 =
          (7 / 6 * (r + s) + (u * (r + s)) * z / 3) *
            (d / (r + s) * (r + s)) by ring, hu', hd']
      ring
    _ ≤ Real.sqrt 3 * (1 - u ^ 2 / 2) * (r + s) ^ 2 := hb'
    _ = (r ^ 2 + s ^ 2) * Real.sqrt 3 := by
      rw [show Real.sqrt 3 * (1 - u ^ 2 / 2) * (r + s) ^ 2 =
          Real.sqrt 3 * ((r + s) ^ 2 - (u ^ 2 * (r + s) ^ 2) / 2) by ring, hu]
      ring

private theorem pair_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hxy : x ≠ y) :
    (7 / 6 * (‖x‖ + ‖y‖) + (2 / 3) *
      inner ℝ ((Real.sqrt ‖x‖)⁻¹ • x) ((Real.sqrt ‖y‖)⁻¹ • y)) / Real.sqrt 3 ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / ‖x - y‖ := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hxy' : 0 < ‖x‖ * ‖y‖ := mul_pos hx hy
  let z := inner ℝ x y / (‖x‖ * ‖y‖)
  obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_real_inner_le_norm x y)
  have hz₀ : -1 ≤ z := by
    apply (le_div_iff₀ hxy').2
    linarith
  have hz₁ : z ≤ 1 := by
    apply (div_le_iff₀ hxy').2
    simpa using hhi
  have hdist : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * z := by
    rw [norm_sub_sq_real]
    dsimp [z]
    field_simp
    ring
  have hz :
      inner ℝ ((Real.sqrt ‖x‖)⁻¹ • x) ((Real.sqrt ‖y‖)⁻¹ • y) =
        (Real.sqrt ‖x‖ * Real.sqrt ‖y‖) * z := by
    rw [real_inner_smul_left, real_inner_smul_right]
    dsimp [z]
    have hxr := Real.sq_sqrt hx.le
    have hyr := Real.sq_sqrt hy.le
    field_simp
    rw [hxr, hyr]
    ring
  rw [hz]
  simpa only [mul_assoc] using pair_unscaled _ _ _ _ hx hy hd hz₀ hz₁ hdist

theorem outerThree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hz : 0 < ‖z‖)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 / Real.sqrt 3 * (‖x‖ + ‖y‖ + ‖z‖) ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / ‖x - y‖ +
      (‖x‖ ^ 2 + ‖z‖ ^ 2) / ‖x - z‖ +
      (‖y‖ ^ 2 + ‖z‖ ^ 2) / ‖y - z‖ := by
  let X := (Real.sqrt ‖x‖)⁻¹ • x
  let Y := (Real.sqrt ‖y‖)⁻¹ • y
  let Z := (Real.sqrt ‖z‖)⁻¹ • z
  have norm_scale (v : E) (hv : 0 < ‖v‖) : ‖(Real.sqrt ‖v‖)⁻¹ • v‖ ^ 2 = ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ‖v‖)⁻¹)]
    rw [inv_mul_eq_div, div_pow, Real.sq_sqrt hv.le, sq, mul_div_cancel_right₀ _ hv.ne']
  have hGram : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖ +
      2 * (inner ℝ X Y + inner ℝ X Z + inner ℝ Y Z) := by
    have h := sq_nonneg ‖X + Y + Z‖
    rw [norm_add_sq_real, norm_add_sq_real X Y, inner_add_left, norm_scale x hx,
      norm_scale y hy, norm_scale z hz] at h
    linarith only [h]
  have hp := pair_vector x y hx hy hxy
  have hq := pair_vector x z hx hz hxz
  have hr := pair_vector y z hy hz hyz
  change (7 / 6 * (‖x‖ + ‖y‖) + 2 / 3 * inner ℝ X Y) / _ ≤ _ at hp
  change (7 / 6 * (‖x‖ + ‖z‖) + 2 / 3 * inner ℝ X Z) / _ ≤ _ at hq
  change (7 / 6 * (‖y‖ + ‖z‖) + 2 / 3 * inner ℝ Y Z) / _ ≤ _ at hr
  have h₃ : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs := add_le_add (add_le_add hp hq) hr
  apply le_trans _ hs
  field_simp
  linarith only [hGram]

theorem he4_margin : (0 : ℚ) < 2 * (-21 / 2) + 2 * (-771 / 100) + 25
    - 4 * (-2903 / 1000) := by norm_num

#print axioms outerThree
#print axioms he4_margin

end AtomicIonization.HeliumDianion
