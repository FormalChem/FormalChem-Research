module

public import FormalChemResearch.PerdewSunFx.D128
public import FormalChemResearch.PerdewSunFx.D512
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace FormalChemResearch.PerdewSunFx

open Real

@[expose] noncomputable def dirac : ℝ := 3 / 4 * (6 / π) ^ (1 / 3 : ℝ)

private theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem convert_budget {c q u f : ℝ} (hc : c < q)
    (hu : 0 < u) (hf : 0 < f) (h₁ : q^3 < u^3 * 2)
    (h₂ : q^3 * 3.14159265358979323847 < f^3 * (3/4)^3 * 6) :
    c / (2 : ℝ)^(1/3 : ℝ) < u ∧ c / dirac < f := by
  have hd : 0 < dirac := by unfold dirac; positivity
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr
    refine hc.trans (lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_)
    rw [mul_pow, cube_root (by norm_num)]
    exact h₁
  · apply (div_lt_iff₀ hd).mpr
    refine hc.trans (lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_)
    unfold dirac
    rw [mul_pow, mul_pow, cube_root (by positivity), ← mul_assoc, ← mul_div_assoc]
    apply (lt_div_iff₀ Real.pi_pos).mpr
    by_cases hq : 0 ≤ q
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le
        (pow_nonneg hq _)) h₂
    · have hn : q^3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (le_of_not_ge hq)
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le) (by positivity)

theorem D128.normalizations :
    D128.budget / (2 : ℝ)^(1/3 : ℝ) < 866718439880 / 10^12 ∧
    D128.budget / dirac < 1173526710847 / 10^12 := by
  apply convert_budget D128.budget_lt <;> norm_num

theorem D512.normalizations :
    D512.budget / (2 : ℝ)^(1/3 : ℝ) < 866593625011 / 10^12 ∧
    D512.budget / dirac < 1173357712963 / 10^12 := by
  apply convert_budget D512.budget_lt <;> norm_num

theorem enhancement_of_bound {e moment : ℝ} (hm : 0 < moment)
    (he : e ≤ D512.budget * moment) :
    e / (dirac * moment) < 1.174 := by
  have hd : 0 < dirac := by unfold dirac; positivity
  rw [div_lt_iff₀ (by positivity), ← mul_assoc]
  exact he.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp
    (D512.normalizations.2.trans (by norm_num))) hm)

end FormalChemResearch.PerdewSunFx
