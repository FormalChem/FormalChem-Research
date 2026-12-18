import Stage7CClosure.SmallCommon

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem scaled_e {lo hi : ℝ} (hh : 0 ≤ hi) (hu : hi ≤ 768)
    (b : Fin certificate.nBE) (i : Option EI) (j : EI) :
    cBlockAbsWeight (certificate.E b) i (some j) *
      s7HermSmallIv certificate tSmall lo hi i (some j) ≤ 1 / 200000 := by
  let k := match i with
    | none => j.2.val
    | some p => p.2.val + j.2.val
  have hk : orderCap i * orderCap (some j) * lagTail k 0 ≤ 2000000000 := by
    cases i with
    | none => simpa only [k, orderCap, one_mul] using single_limit j.2
    | some p => exact pair_limit p.2 j.2
  have he : s7HermSmallIv certificate tSmall lo hi i (some j) =
      hi * (tSmall^3 * s6Pi32 (rateE j.1) * lagTail k 0) := by cases i <;> rfl
  rw [he]
  have hp := s6Pi32_nonneg (certificate.p_pos j.1).le
  have ht := lagTail_nonneg k 0
  have hs : 0 ≤ tSmall := by unfold tSmall; positivity
  have ha := cap_nonneg i
  have hb := cap_nonneg (some j)
  have hx : 0 ≤ s6Pi32 (rateE j.1) := hp
  refine (mul_le_mul_of_nonneg_right (e_pair_weight b i (some j))
    (by positivity : 0 ≤ hi * (tSmall^3 * s6Pi32 (rateE j.1) * lagTail k 0))).trans ?_
  calc
    _ = (8 * tSmall^3 * hi * s6Pi32 (rateE j.1)) *
        (orderCap i * orderCap (some j) * lagTail k 0) := by ring
    _ ≤ (8 * tSmall^3 * 768 * 5000) * 2000000000 := by
      apply mul_le_mul _ hk (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        ((pref_le j.1).1.trans (pref_le j.1).2) hx (by positivity)
    _ ≤ _ := by norm_num [tSmall]

theorem hermDen_pos : (0:ℝ) < hermDen := by
  have h := unit_pos
  have ht := lagDen_pos
  unfold hermDen
  push_cast
  positivity

theorem split_herm_den (k p x h r s : ℕ) :
    ((k:ℝ)/100 * 3) * (((h:ℝ) / r) * ((p / 10000 : ℝ) * (x / (s:ℝ)))) =
      3 * (h : ℝ) * (k*p*x : ℕ) / ((r*100*10000*s : ℕ) : ℝ) := by
  have H (r s a b c d : ℝ) : (a/100 * 3) * (d/r * (b/10000 * (c/s))) =
      3*d*(a*b*c) / (r*100*10000*s) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact H r s k p x h

theorem direct_e (lo hi : ℕ) (i : Fin 8) (k : Fin 7) :
    (∑ b, cBlockAbsWeight (certificate.E b) (some (i,k)) none *
      s7HermSmallIv certificate tSmall (location lo) (location hi) (some (i,k)) none) ≤
      3 * (hi : ℝ) * (scaleK k.val * pref i.val * lagN k.val (arg i.val lo) : ℕ) / hermDen := by
  rw [← Finset.sum_mul]
  change _ * (location hi * (s6Pi32 (rateE i) * lagTail k.val (rateE i * location lo^2))) ≤ _
  have hx := loc_nonneg hi
  have hy : 0 ≤ s6Pi32 (rateE i) := s6Pi32_nonneg (certificate.p_pos i).le
  have hz := lagTail_nonneg k.val (rateE i * location lo^2)
  have hc : 0 ≤ K k := cap_nonneg (some (i,k))
  refine (mul_le_mul (e_column (i,k)) (mul_le_mul_of_nonneg_left (mul_le_mul
    (pref_le i).1 (tail_le (k := k.val) (by omega) (arg_le i lo)) hz
    (hy.trans (pref_le i).1)) hx) (by positivity) (mul_nonneg hc (by norm_num))).trans_eq ?_
  exact split_herm_den (scaleK k.val) (pref i.val) (lagN k.val (arg i.val lo)) hi unitR lagDen

theorem small_e (lo hi : ℕ) (hu : location hi ≤ 768) :
    (∑ b, ∑ i, ∑ j, cBlockAbsWeight (certificate.E b) i j *
      s7HermSmallIv certificate tSmall (location lo) (location hi) i j) ≤
      3 * (hi : ℝ) * hermN lo / hermDen + 1 / 2 := by
  change (∑ b, ∑ i : Option EI, ∑ j : Option EI, _ ) ≤ _
  rw [split_sum _ (fun _ => mul_zero _)]
  apply add_le_add
  · rw [Fintype.sum_prod_type]
    simp only [hermN, total_fin, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => direct_e lo hi i k
  · refine (sum_le (fun b => sum_card (fun i => sum_card
      (scaled_e (lo := location lo) (loc_nonneg hi) hu b i)))).trans ?_
    change ((30:ℕ):ℝ) * (_ * (_ * (1 / 200000))) ≤ _
    norm_num [EI]

end Stage7C
