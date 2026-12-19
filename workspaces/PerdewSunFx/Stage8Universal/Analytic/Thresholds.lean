import Mathlib

noncomputable section
namespace Stage8Universal
open Real Finset

private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (h : x < 1) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1 : ℝ)^i * (x^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2*k+1), (-1 : ℝ)^i * (x^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ)) := by
  have ha : Antitone (fun i : ℕ => x^(2*i+1) / (↑(2*i+1 : ℕ) : ℝ)) := by
    intro i j hij
    refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx h.le (by omega))
      (by positivity) ?_
    exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hs := (Real.hasSum_arctan (x := x) (by rwa [Real.norm_eq_abs, abs_of_nonneg hx])).tendsto_sum_nat
  simp only [mul_div_assoc] at hs
  exact ⟨ha.alternating_series_le_tendsto hs k, ha.tendsto_le_alternating_series hs k⟩

set_option maxHeartbeats 2000000 in
theorem machin : Real.pi < 3141592653589794 / 10^15 := by
  have a := (atan_bounds (x := 5⁻¹) (by norm_num) (by norm_num) 5).2
  have b := (atan_bounds (x := 239⁻¹) (by norm_num) (by norm_num) 2).1
  norm_num [Finset.sum_range_succ] at a b
  linarith only [a, b, Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

def spin (c : ℝ) := c / (2 : ℝ) ^ (1/3 : ℝ)
def enhancement (c : ℝ) := c * (32 * Real.pi / 81) ^ (1/3 : ℝ)
def cost (α I : ℝ) := α + 2 * Real.pi * I / α^2

theorem cost_lt {I c : ℝ} (hc : 0 < c) (hi : 0 ≤ I)
    (h : 27 * (3141592653589794 / 10^15) * I < 2 * c^3) :
    cost (2*c/3) I < c := by
  have hm := mul_le_mul_of_nonneg_right machin.le hi
  unfold cost
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith only [h, hm]

private theorem third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem spin_lt {c u : ℝ} (h : c^3 < 2*u^3) : spin c < u := by
  apply lt_of_not_ge
  intro he
  have hh := (Odd.strictMono_pow (show Odd 3 by decide)).monotone he
  rw [spin, div_pow, third_pow (by norm_num)] at hh
  linarith

theorem enhancement_lt {c f : ℝ} (hc : 0 ≤ c)
    (h : c^3 * 32 * (3141592653589794 / 10^15) < 81 * f^3) : enhancement c < f := by
  apply lt_of_not_ge
  intro he
  have hh := (Odd.strictMono_pow (show Odd 3 by decide)).monotone he
  rw [enhancement, mul_pow, third_pow (by positivity)] at hh
  linarith only [hh, h, mul_le_mul_of_nonneg_left machin.le (pow_nonneg hc 3)]

end Stage8Universal
