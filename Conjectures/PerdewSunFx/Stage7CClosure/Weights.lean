import Stage7CClosure.Certificate
import PerdewSunSchurPSD6.S6CompactInterior

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem sum_le {n : ℕ} {f : Fin n → ℝ} {x : ℝ}
    (h : ∀ i, f i ≤ x) : ∑ i, f i ≤ n * x := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (g := fun _ => x) (fun i _ => h i)

theorem e_weight (b : Fin certificate.nBE) (i : Fin 8 × Fin 7) :
    cBlockAbsWeight (certificate.E b) (some i) none ≤ 8 * 36 * 36 := by
  let B := block blocksE b.val
  have hm : B ∈ blocksE := block_in blocksE b
  have hr := List.all_eq_true.mp eRows B hm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hc (l : Fin B.rows.length) (j : ℕ) (hj : j < 57) :
      ‖(row B l.val).coord j‖ ≤ 36 := by
    have hu := List.all_eq_true.mp (List.all_eq_true.mp normsE B hm) _ (row_in B l)
    have ht := each_lt (List.all_eq_true.mp hr.2 _ (row_in B l)) hj
    have h : ((row B l.val).mag j : ℝ) ≤ 36 * 2^52 := by
      exact_mod_cast (of_decide_eq_true ht : (row B l.val).mag j ≤ 36 * 2^52)
    exact (Row.coord_le hu hj).trans ((div_le_iff₀ (by positivity)).mpr h)
  have hn : (B.rows.length : ℝ) ≤ 8 := by exact_mod_cast hr.1
  unfold cBlockAbsWeight
  refine (sum_le (x := 36 * 36) fun l => ?_).trans ?_
  · exact mul_le_mul (hc l _ (show eIndex i + 1 < 57 by unfold eIndex; omega))
      (hc l 0 (by decide +kernel)) (norm_nonneg _) (by norm_num)
  · change (B.rows.length : ℝ) * _ ≤ _
    linarith

theorem y_weight (b : Fin certificate.nBY) (i : Fin 14) :
    cBlockAbsWeight (certificate.Y b) (some i) none ≤ 6 / 16 := by
  let B := block blocksY b.val
  have hm : B ∈ blocksY := block_in blocksY b
  have hr := List.all_eq_true.mp yRows B hm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hn : (B.rows.length : ℝ) ≤ 6 := by exact_mod_cast hr.1
  unfold cBlockAbsWeight
  refine (sum_le (x := 1 * (1 / 16)) fun l => ?_).trans ?_
  · let r := row B l.val
    have hl : r ∈ B.rows := row_in B l
    have hu := List.all_eq_true.mp (List.all_eq_true.mp normsY B hm) r hl
    have ht := List.all_eq_true.mp hr.2 r hl
    rw [Bool.and_eq_true, decide_eq_true_eq] at ht
    have h0 : (r.mag 0 : ℝ) ≤ 2^48 := by exact_mod_cast ht.1
    have hi : i.val + 1 < 15 := by omega
    have h : (r.mag (i.val + 1) : ℝ) ≤ 2^52 := by
      exact_mod_cast (of_decide_eq_true (each_lt ht.2 hi) : r.mag (i.val+1) ≤ 2^52)
    exact mul_le_mul ((Row.coord_le hu hi).trans (by linarith : (r.mag (i.val+1) : ℝ) / 2^52 ≤ 1))
      ((Row.coord_le hu (by decide +kernel : 0 < 15)).trans (by linarith : (r.mag 0 : ℝ) / 2^52 ≤ 1 / 16))
      (norm_nonneg _) (by norm_num)
  · change (B.rows.length : ℝ) * _ ≤ _
    linarith

end Stage7C
