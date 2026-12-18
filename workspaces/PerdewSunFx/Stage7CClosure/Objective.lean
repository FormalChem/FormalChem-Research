import Stage7CClosure.Certificate
import Stage7CClosure.Profile
import Stage7CClosure.RationalCover
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD6

def C : ℝ :=
  1088987767448256003590016516291247329005352527828459227 /
  996920996838686904677855295210258432000000000000000000

theorem pi_upper : Real.pi < 6283185307179586477 / 2000000000000000000 :=
  Real.pi_lt_d20.trans (by norm_num)

theorem budget :
    (spec.alpha : ℝ) + c0C certificate +
      4 * Real.pi * (∫ u in Set.Ioi (0 : ℝ), u * profile u) ≤ C := by
  rw [contact_cost, profile_integral.2]
  change (damping : ℝ) + _ + _ ≤ C
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pi_upper.le (by norm_num : (0 : ℝ) ≤ 4)) (by positivity))).trans ?_
  norm_num [damping, momentN, C]

theorem C_lt : C < 109235112 / 100000000 := by norm_num [C]

theorem targets :
    C / 2 ^ (1 / 3 : ℝ) < 866999658503320374 / 10^18 ∧
    C / (3 / 4 * (6 / Real.pi) ^ (1 / 3 : ℝ)) < 1173907477600585971 / 10^18 := by
  have hcube (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hc : 0 ≤ C := by unfold C; positivity
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    apply (pow_lt_pow_iff_left₀ hc (by positivity) (by decide +kernel : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hcube 2 (by norm_num)]
    norm_num [C]
  · rw [div_lt_iff₀ (by positivity)]
    apply (pow_lt_pow_iff_left₀ hc (by positivity) (by decide +kernel : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, hcube _ (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      lt_div_iff₀ Real.pi_pos]
    refine (mul_lt_mul_of_pos_left pi_upper (by unfold C; positivity)).trans ?_
    norm_num [C]

end Stage7C
