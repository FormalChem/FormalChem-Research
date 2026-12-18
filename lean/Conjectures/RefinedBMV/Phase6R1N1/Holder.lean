import Conjectures.RefinedBMV.Phase6R1N1.Foundation

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RefinedBMV.Phase6R1N1
open Finset
variable {d m : ℕ}

-- Equal-exponent Hölder with the weights absorbed into the columns.
private theorem holder (hm : 0 < m) (x : Fin d → Fin m → ℝ)
    (hx : ∀ i j, 0 ≤ x i j) :
    (∑ i, (∏ j, x i j) ^ (m : ℝ)⁻¹) ^ m ≤ ∏ j, ∑ i, x i j := by
  let s := fun j => ∑ i, x i j
  have hs (j) : 0 ≤ s j := sum_nonneg fun i _ => hx i j
  have hp : 0 ≤ ∏ j, s j := prod_nonneg fun j _ => hs j
  by_cases h : ∀ j, s j ≠ 0
  · have hpos : 0 < ∏ j, s j := prod_pos fun j _ => lt_of_le_of_ne (hs j) (h j).symm
    have hw : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by simp [hm.ne']
    have hi (i : Fin d) :
        (∏ j, x i j) ^ (m : ℝ)⁻¹ / (∏ j, s j) ^ (m : ℝ)⁻¹ ≤
          ∑ j, (m : ℝ)⁻¹ * (x i j / s j) := by
      rw [← Real.div_rpow (prod_nonneg fun j _ => hx i j) hp, ← prod_div_distrib,
        ← Real.finsetProd_rpow _ _ (fun j _ => div_nonneg (hx i j) (hs j))]
      exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun _ _ => by positivity) hw
        (fun j _ => div_nonneg (hx i j) (hs j))
    have hh := sum_le_sum (s := univ) fun i _ => hi i
    rw [← sum_div, sum_comm, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)] at hh
    simp_rw [← mul_sum, ← sum_div, show ∀ j, (∑ i, x i j) / s j = 1 from
      fun j => div_self (h j)] at hh
    simp [hm.ne'] at hh
    exact (pow_le_pow_left₀ (sum_nonneg fun i _ =>
      Real.rpow_nonneg (prod_nonneg fun j _ => hx i j) _) hh m).trans_eq
        (Real.rpow_inv_natCast_pow hp hm.ne')
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hx i j)).mp hj
    have he (i) : ∏ k, x i k = 0 := prod_eq_zero (mem_univ j) (hz i (mem_univ i))
    simp only [he, Real.zero_rpow (show (m : ℝ)⁻¹ ≠ 0 by positivity), sum_const_zero, zero_pow hm.ne']
    exact hp

theorem weighted_holder (hm : 0 < m) (a w : Fin d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) (c : Fin m → ℕ) :
    (∑ i, w i * a i ^ (((∑ j, c j : ℕ) : ℝ) / m)) ^ m ≤
      ∏ j, ∑ i, w i * a i ^ c j := by
  have he (i) : (∏ j, w i * a i ^ c j) ^ (m : ℝ)⁻¹ =
      w i * a i ^ (((∑ j, c j : ℕ) : ℝ) / m) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, Real.mul_rpow (pow_nonneg (hw i) _) (pow_nonneg (ha i) _),
      ← Real.rpow_natCast_mul (hw i), mul_inv_cancel₀ (by positivity), Real.rpow_one,
      ← Real.rpow_natCast_mul (ha i), div_eq_mul_inv]
  simpa only [he] using holder hm (fun i j => w i * a i ^ c j)
    (fun i j => mul_nonneg (hw i) (pow_nonneg (ha i) _))

end RefinedBMV.Phase6R1N1
