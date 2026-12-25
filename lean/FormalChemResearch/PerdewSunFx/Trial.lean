module

public import FormalChemResearch.PerdewSunFx.Polynomial
public import Mathlib.Analysis.Real.Pi.Bounds

public section

namespace FormalChemResearch.PerdewSunFx.Radial

open Real

/-- Power basis of the integer trial amplitude on the unit interval. -/
def trial : List ℚ := [100081, -5760, -643860, -1940640, 20088810, -63325080,
  112029750, -122992080, 83506590, -32248200, 5430389]

def cube := product (product trial trial) trial
def enclosed := primitive (0 :: 0 :: cube)
def moment := primitive (0 :: 0 :: product cube trial)
def interaction := primitive (product (0 :: cube) enclosed)

@[expose] def massValue : ℚ := 2467727290507617374344033 / 401120980260
@[expose] def momentValue : ℚ := 2355279223502420823810751832659513 / 6541380665835015
def pairValue : ℚ :=
  598291081604774588800215884649723218677799477379288299587496669 /
  5269245016447331984185703507548022400

set_option maxRecDepth 8192 in
theorem exact_coefficients : enclosed.sum = massValue ∧ moment.sum = momentValue ∧
    2 * interaction.sum = pairValue := by decide +kernel

@[expose] noncomputable def amplitude (r : ℝ) := eval r trial

theorem enclosed_eq (x : ℝ) : eval x enclosed =
    ∫ r in (0 : ℝ)..x, r^2 * amplitude r^3 := by
  rw [enclosed, primitive_sound]
  apply intervalIntegral.integral_congr
  intro r _
  simp [eval, cube, eval_product, amplitude]
  ring

theorem trial_mass : (∫ r in (0 : ℝ)..1, r^2 * amplitude r^3) = massValue := by
  rw [← enclosed_eq, eval_one, exact_coefficients.1]

theorem trial_moment : (∫ r in (0 : ℝ)..1, r^2 * amplitude r^4) = momentValue := by
  rw [← exact_coefficients.2.1, ← eval_one, moment, primitive_sound]
  apply intervalIntegral.integral_congr
  intro r _
  simp [eval, cube, eval_product, amplitude]
  ring

theorem trial_interaction :
    2 * (∫ r in (0 : ℝ)..1, r * amplitude r^3 *
      (∫ t in (0 : ℝ)..r, t^2 * amplitude t^3)) = pairValue := by
  rw [← exact_coefficients.2.2, Rat.cast_mul, Rat.cast_ofNat, ← eval_one,
    interaction, primitive_sound]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← enclosed_eq]
  simp only [Rat.cast_zero, zero_add, eval_product, eval, cube, amplitude]
  ring

theorem trial_cube_lower :
    (1091817185 / 10^9 : ℝ)^3 <
    π * (pairValue : ℝ)^3 / (2 * (massValue : ℝ)^2 * (momentValue : ℝ)^3) := by
  unfold pairValue massValue momentValue
  push_cast
  grw [← Real.pi_gt_d20]
  norm_num

theorem trial_nonnegative {r : ℝ} (h : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ amplitude r := by
  have hr := h.1
  have hs := sub_nonneg.mpr h.2
  have eq : amplitude r =
      100081 * (1-r)^10 + 995050 * r * (1-r)^9 + 3807945 * r^2 * (1-r)^8 +
      4710840 * r^3 * (1-r)^7 + 9009420 * r^4 * (1-r)^6 + 4892832 * r^5 * (1-r)^5 +
      4035150 * r^6 * (1-r)^4 + 1199640 * r^7 * (1-r)^3 + 304965 * r^8 * (1-r)^2 +
      28810 * r^9 * (1-r) := by
    norm_num [amplitude, trial, eval]
    ring
  rw [eq]
  positivity

theorem radial_trial_lower :
    (1091817185 / 10^9 : ℝ)^3 <
    π * (2 * (∫ r in (0 : ℝ)..1, r * amplitude r^3 *
      (∫ t in (0 : ℝ)..r, t^2 * amplitude t^3)))^3 /
    (2 * (∫ r in (0 : ℝ)..1, r^2 * amplitude r^3)^2 *
      (∫ r in (0 : ℝ)..1, r^2 * amplitude r^4)^3) := by
  rw [trial_interaction, trial_mass, trial_moment]
  exact trial_cube_lower

end FormalChemResearch.PerdewSunFx.Radial
