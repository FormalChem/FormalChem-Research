import Stage7CClosure.SmallCommon

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem y_max (i : Fin 14) : rateY i ≤ 500 := by
  by_cases h : i = 0
  · rw [h, rateY_zero]; norm_num
  · exact (rateY_range i h).2

theorem yuk_direct_limit (lo : ℕ) (i : Fin 14) :
    rateY i ^ 2 * Real.exp (-rateY i * location lo) * 196 ≤ yukN lo := by
  have hx := loc_nonneg lo
  have ha : 0 < rateY i := certificate.y_pos i
  have he := pow_mul_exp_neg_half_le 2 (show 0 ≤ 2 * (rateY i * location lo) by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  have he' : rateY i ^ 2 * Real.exp (-rateY i * location lo) * (location lo)^2 ≤ 4 := by
    rw [← neg_mul] at he
    have he2 := Real.exp_le_one_iff.mpr (by norm_num : -((2:ℕ) : ℝ) ≤ 0)
    push_cast at he he2
    nlinarith only [he,he2]
  have h0 : 0 ≤ rateY i ^ 2 * Real.exp (-rateY i * location lo) := by positivity
  unfold yukN
  split
  · have h := mul_le_of_le_one_right (sq_nonneg (rateY i))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx))
    have hu := h.trans (pow_le_pow_left₀ ha.le (y_max i) 2)
    push_cast
    linarith only [hu]
  · rename_i h
    have hx1 : 1 ≤ location lo := (le_div_iff₀ unit_pos).mpr (by
      rw [one_mul]; exact_mod_cast not_lt.mp h)
    split
    · have hx2 : 1 ≤ (location lo)^2 := one_le_pow₀ hx1
      push_cast
      nlinarith only [he',mul_le_mul_of_nonneg_left hx2 h0]
    · rename_i hh
      have hx32 : 32 ≤ location lo := (le_div_iff₀ unit_pos).mpr (by exact_mod_cast not_lt.mp hh)
      have hx2 : (32:ℝ)^2 ≤ (location lo)^2 := pow_le_pow_left₀ (by norm_num) hx32 2
      push_cast
      nlinarith only [he',mul_le_mul_of_nonneg_left hx2 h0,h0]

theorem direct_y (lo hi : ℕ) (b : Fin certificate.nBY) (i : Fin 14) :
    cBlockAbsWeight (certificate.Y b) (some i) none *
    s7YukSmallIv certificate tSmall (location lo) (location hi) (some i) none ≤
      (yukN lo : ℝ) / (4 * 14 * 7) := by
  change _ * ((rateY i)^2 / (4*Real.pi) * Real.exp (-rateY i * location lo)) ≤ _
  refine (mul_le_mul (y_all_weight b (some i) none)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
      (by norm_num : (0:ℝ) < 4 * 3) (mul_le_mul_of_nonneg_left Real.pi_gt_three.le
        (by norm_num : (0:ℝ) ≤ 4))) (Real.exp_pos _).le) (by positivity) (by norm_num)).trans ?_
  linarith only [yuk_direct_limit lo i]

theorem scaled_y (lo hi : ℕ) (hu : location hi ≤ 768) (b : Fin certificate.nBY)
    (i : Option (Fin 14)) (j : Fin 14) :
    cBlockAbsWeight (certificate.Y b) i (some j) *
    s7YukSmallIv certificate tSmall (location lo) (location hi) i (some j) ≤ 1 / 10000 := by
  have hj : 0 < rateY j := certificate.y_pos j
  have hhi := loc_nonneg hi
  have ht : 0 ≤ tSmall := by unfold tSmall; positivity
  have hsq := pow_le_pow_left₀ (mul_nonneg hj.le ht)
    (mul_le_mul_of_nonneg_right (y_max j) ht) 2
  have hpi : (12:ℝ) ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  cases i with
  | none =>
    change _ * ((rateY j * tSmall)^2 / (4*Real.pi)) ≤ _
    refine (mul_le_mul (y_all_weight b none (some j))
      (div_le_div₀ (by positivity) hsq (by norm_num) hpi) (by positivity) (by norm_num)).trans ?_
    norm_num [tSmall]
  | some i =>
    have hi' : 0 < rateY i := certificate.y_pos i
    change _ * (location hi * (rateY i * (rateY j * tSmall)^2) / (4*Real.pi)) ≤ _
    have H := mul_le_mul hu (mul_le_mul (y_max i) hsq (by positivity) (by norm_num))
      (by positivity) (by norm_num)
    refine (mul_le_mul (y_all_weight b (some i) (some j))
      (div_le_div₀ (by positivity) H (by norm_num) hpi) (by positivity) (by norm_num)).trans ?_
    norm_num [tSmall]

theorem small_y (lo hi : ℕ) (hu : location hi ≤ 768) :
    (∑ b, ∑ i, ∑ j, cBlockAbsWeight (certificate.Y b) i j *
      s7YukSmallIv certificate tSmall (location lo) (location hi) i j) ≤
      (yukN lo : ℝ) / 4 + 1 / 2 := by
  change (∑ b, ∑ i : Option (Fin 14), ∑ j : Option (Fin 14), _) ≤ _
  rw [split_sum _ (fun _ => mul_zero _)]
  apply add_le_add
  · refine (sum_le (fun i => sum_le (fun b => direct_y lo hi b i))).trans ?_
    change ((14:ℕ):ℝ) * (((7:ℕ):ℝ) * _) ≤ _
    push_cast
    exact le_of_eq (by ring)
  · refine (sum_le (fun b => sum_card (fun i => sum_le (scaled_y lo hi hu b i)))).trans ?_
    change ((7:ℕ):ℝ) * (_ * _) ≤ _
    norm_num

end Stage7C
