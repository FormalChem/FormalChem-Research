import Stage7CClosure.LagTail

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

abbrev EI := Fin 8 × Fin 7
def orderCap : Option EI → ℝ
  | none => 1
  | some i => K i.2

theorem cap_nonneg (i : Option EI) : 0 ≤ orderCap i := by
  cases i <;> simp only [orderCap, K] <;> positivity

theorem e_norm (b : Fin certificate.nBE) (l : Fin (certificate.E b).rank)
    (i : Option EI) : ‖(certificate.E b).coeff l i‖ ≤ orderCap i := by
  let B := block blocksE b.val
  have hm : B ∈ blocksE := block_in blocksE b
  let r := row B l.val
  have hr : r ∈ B.rows := row_in B l
  have hu := List.all_eq_true.mp (List.all_eq_true.mp normsE B hm) r hr
  have ht := List.all_eq_true.mp (List.all_eq_true.mp order_limits B hm) r hr
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht
  cases i with
  | none =>
    have hc : (r.mag 0 : ℝ) ≤ 2^52 := by exact_mod_cast ht.1
    exact (Row.coord_le hu (by decide +kernel : 0 < 57)).trans (by change _ ≤ (1:ℝ); linarith)
  | some i =>
    have hc := each_lt (each_lt ht.2 i.1.isLt) i.2.isLt
    rw [decide_eq_true_eq] at hc
    have hh : (100:ℝ) * r.mag (eIndex i + 1) ≤ scaleK i.2.val * (2:ℝ)^52 := by
      unfold eIndex; exact_mod_cast hc
    refine (Row.coord_le hu (show eIndex i + 1 < 57 by unfold eIndex; omega)).trans ?_
    rw [orderCap, K, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith

theorem e_pair_weight (b : Fin certificate.nBE) (i j : Option EI) :
    cBlockAbsWeight (certificate.E b) i j ≤ 8 * (orderCap i * orderCap j) := by
  have hr := List.all_eq_true.mp eRows _ (block_in blocksE b)
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hn : ((certificate.E b).rank : ℝ) ≤ 8 := by
    exact_mod_cast (hr.1 : (certificate.E b).rank ≤ 8)
  exact (sum_le (fun l => mul_le_mul (e_norm b l i) (e_norm b l j)
    (norm_nonneg _) (cap_nonneg i))).trans
      (mul_le_mul_of_nonneg_right hn (mul_nonneg (cap_nonneg i) (cap_nonneg j)))

theorem e_column (i : EI) :
    (∑ b, cBlockAbsWeight (certificate.E b) (some i) none) ≤ K i.2 * 3 := by
  have ht : (eContact : ℝ) ≤ 3 * 2^52 := by exact_mod_cast contact_limit
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^52)).mpr ht) (by unfold K; positivity : (0:ℝ) ≤ K i.2))
  simp only [eContact, total_fin, Finset.sum_div, Finset.mul_sum, cBlockAbsWeight]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => ?_
  have hm := block_in blocksE b
  have hu := List.all_eq_true.mp (List.all_eq_true.mp normsE _ hm) _ (row_in _ l)
  exact mul_le_mul (e_norm b l (some i)) (Row.coord_le hu (by decide +kernel : 0 < 57))
    (norm_nonneg _) (cap_nonneg (some i))

theorem y_all_weight (b : Fin certificate.nBY) (i j : Option (Fin 14)) :
    cBlockAbsWeight (certificate.Y b) i j ≤ 6 := by
  let B := block blocksY b.val
  have hm : B ∈ blocksY := block_in blocksY b
  have hr := List.all_eq_true.mp yRows B hm
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hn : (B.rows.length : ℝ) ≤ 6 := by exact_mod_cast hr.1
  have hy (l : Fin (certificate.Y b).rank) (i : Option (Fin 14)) :
      ‖(certificate.Y b).coeff l i‖ ≤ 1 := by
    let r := row B l.val
    have hl : r ∈ B.rows := row_in B l
    have hu := List.all_eq_true.mp (List.all_eq_true.mp normsY B hm) r hl
    have ht := List.all_eq_true.mp hr.2 r hl
    rw [Bool.and_eq_true] at ht
    have he (n : ℕ) (h : n < 15) : ‖r.coord n‖ ≤ 1 := by
      have H : (r.mag n : ℝ) ≤ 2^52 := by
        exact_mod_cast (of_decide_eq_true (each_lt ht.2 h) : r.mag n ≤ 2^52)
      exact (Row.coord_le hu h).trans (by linarith)
    cases i with
    | none => exact he 0 (by decide +kernel)
    | some i => exact he (i.val+1) (by omega)
  refine (sum_le (fun l => mul_le_mul (hy l i) (hy l j) (norm_nonneg _) zero_le_one)).trans ?_
  rw [one_mul, mul_one]
  exact hn

end Stage7C
