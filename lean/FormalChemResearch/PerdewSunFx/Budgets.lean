module

public import FormalChemResearch.PerdewSunFx.Control
public import FormalChemResearch.PerdewSunFx.Reciprocal
public import FormalChemResearch.PerdewSunFx.Gram128
public import FormalChemResearch.PerdewSunFx.Sub120.Data

public section
namespace FormalChemResearch.PerdewSunFx

open MeasureTheory Set Real Envelope Reciprocal
open scoped ENNReal

namespace D128

theorem cap_from_factors :
    tailCap = 1 + ((factors.map fun r => r.weight * normAux 1 r.coefficients).sum : ℝ) /
      (16 * 10^73) := by
  rw [laguerre_norm]
  rfl

@[expose] noncomputable def g := witness tailCap lastKnot panels

theorem profile_integral : IntegrableOn (fun x => x*g x) (Ioi 0) ∧
    (∫ x in Ioi 0, x*g x) = objective := by
  exact witness_integral tailCap panels lastKnot numerator (by unfold lastKnot; decide)
    profile_mass.2

theorem exchange_of_chart (G : ℝ → ℝ → ℝ) (hs : ∀ x y, G x y = G y x)
    (positive : PositiveCorrection alpha G)
    (cap : ∀ x y, 0 < x → x ≤ y → 1 + G y x ≤ tailCap)
    (interior : ∀ x y, 0 < x → x ≤ y → x+y < tailCap →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y) :
    ExchangeBound (ENNReal.ofReal budget) := by
  have hn : ∀ x, 0 ≤ x → 0 ≤ g x :=
    witness_nonneg (by unfold tailCap; positivity) _ _
  rw [budget, ← profile_integral.2]
  intro n u ν hp
  refine exchange_of_control (by unfold alpha; positivity) g G hn
    (witness_meas _ _ _) profile_integral.1 hs ?_ positive u ν hp
  intro x y hx hy
  rcases lt_or_ge (x+y) tailCap with h|h
  · exact interior x y hx hy h
  · exact tail_control hx.le (hx.le.trans hy) (hn _ hx.le) (hn _ (hx.le.trans hy))
      (cap x y hx hy) h

theorem enhancement_budget : budget / dirac < 1.174 :=
  normalizations.2.trans (by norm_num)

end D128

namespace D512

theorem profile_integral :
    IntegrableOn (fun x => x*witness tailCap lastKnot panels x) (Ioi 0) ∧
    (∫ x in Ioi 0, x*witness tailCap lastKnot panels x) = objective :=
  witness_integral tailCap panels lastKnot numerator (by unfold lastKnot; decide)
    profile_mass.2

end D512

namespace Sub120

theorem exchange_of_chart (G : ℝ → ℝ → ℝ) (hs : ∀ x y, G x y = G y x)
    (positive : PositiveCorrection price G)
    (h : ∀ x y, 0 < x → x ≤ y → x^3*y^3*(1 - x - y + G y x) ≤
      x^6*curve (0,657925) knots x + y^6*curve (0,657925) knots y) :
    ExchangeBound (ENNReal.ofReal coefficient) := by
  refine exchange_of_control (by unfold price; positivity) g G
    (fun x _ => mul_nonneg (by norm_num) (curve_nonnegative _ _ x))
    (measurable_const.mul (curve_measurable _ _)) cost_integral.1 hs ?_ positive
  intro x y hx hy
  unfold g
  linarith only [h x y hx hy]

private theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem coefficient_polarized : coefficient ≤ 2789639 / 2500000 :=
  coefficient_le.trans (by norm_num)

theorem coefficient_unpolarized :
    coefficient / (2:ℝ)^(1/3:ℝ) ≤ 1107069 / 1250000 := by
  apply (div_le_iff₀ (by positivity)).mpr
  refine coefficient_le.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow, cube_root (by norm_num)]
  norm_num

theorem coefficient_enhancement : coefficient ≤ 2997917 / 2500000 * dirac := by
  refine coefficient_le.trans ?_
  unfold dirac
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, cube_root (by positivity)]
  field_simp
  linarith only [Real.pi_lt_d20]

theorem enhancement_lt_six_fifths : (2997917 : ℝ)/2500000 < 6/5 := by norm_num

theorem improvement_signed : (2789639 : ℝ)/2500000 < 5698489/5000000 := by norm_num

theorem improvement_barrier : (2789639 : ℝ)/2500000 < 3/2 * (π/6)^(1/3 : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  rw [mul_pow, cube_root (by positivity)]
  linarith only [Real.pi_gt_d2]

end Sub120
end FormalChemResearch.PerdewSunFx
