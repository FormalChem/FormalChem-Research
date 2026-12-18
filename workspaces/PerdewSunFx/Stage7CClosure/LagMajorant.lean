import Stage7CClosure.LagMajorantData
import Stage7CClosure.Laguerre
import Stage7CClosure.Dyadic

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6 Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def seriesVal (f : ℕ → ℕ) (x : ℝ) (n : ℕ) := ∑ i ∈ range n, (f i : ℝ) * x^i

theorem product_val (f : ℕ → ℕ) (x : ℝ) :
    seriesVal (productN f) x 104 = seriesVal f x 40 * seriesVal multiplier x 65 := by
  unfold seriesVal productN
  simp only [total_fin, sum_mul]
  simp only [sum_range (n := 40)]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := j.isLt
  generalize j.val = j at *
  rw [show 104 = j + (104-j) by omega, sum_range_add]
  rw [sum_eq_zero (fun k hk => by
    rw [ite_eq_right (not_le.mpr (mem_range.mp hk)), Nat.cast_zero, zero_mul]), zero_add]
  rw [← sum_subset (s₁ := range 65) (range_mono (by omega : 65 ≤ 104-j)) (by
    intro k _ hk
    have hn : ¬ k < 65 := by simpa using hk
    simp [multiplier,hn])]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_mul, pow_add]
  ring

theorem coeff_le (n k : ℕ) (hn : n ≤ 12) (hk : k < 104) :
    |(productN (parityN n 0) k : ℝ) - productN (parityN n 1) k| * 2^256 ≤
      (coeffN n 0 : ℝ) * productN seriesN k := by
  have h := each_lt (each_lt comparison (show n < 13 by omega)) hk
  simp only [compareCoeff, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ := (Nat.cast_le (α := ℝ)).mpr h.1
  have h₂ := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at h₁ h₂
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^256), ← abs_mul, abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem factorial_eq (k : ℕ) : factorialN k = Nat.factorial k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [factorialN, ih, Nat.factorial_succ]

theorem series_le {x : ℝ} (hx : 0 ≤ x) :
    seriesVal seriesN x 40 ≤ 2^256 * Real.exp (x/2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (div_nonneg hx (by norm_num)) 40) (by positivity : (0:ℝ) ≤ 2^256))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hd := down_spec (2^256) (2^j * factorialN j)
  change (seriesN j : ℝ) * ((2^j * factorialN j : ℕ) : ℝ) ≤ ((2^256 : ℕ) : ℝ) at hd
  rw [factorial_eq] at hd
  push_cast at hd
  have hp : (0:ℝ) < Nat.factorial j := by exact_mod_cast Nat.factorial_pos j
  rw [div_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hd (pow_nonneg hx j)]

theorem parity_val (n : ℕ) (hn : n ≤ 12) (x : ℝ) :
    seriesVal (parityN n 0) x 40 - seriesVal (parityN n 1) x 40 =
      (lag n).eval x * 4096 := by
  rw [Polynomial.eval_eq_sum_range' (lag_natDegree_le n |>.trans_lt (by omega : n < 40)),
    sum_mul, seriesVal, seriesVal, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [lag_coeff n hn]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have he : Even j := Nat.even_iff.mpr h
    simp [parityN,h, he.neg_one_pow]
    ring
  · have ho : Odd j := Nat.odd_iff.mpr h
    simp [parityN,h, ho.neg_one_pow]
    ring

/-- For the thirteen orders used here, the constant term of the Laguerre
polynomial already bounds its absolute value after half the Gaussian decay. -/
theorem lag_majorant (n : ℕ) (hn : n ≤ 12) {x : ℝ} (hx : 0 ≤ x) :
    |(lag n).eval x| ≤ (coeffN n 0 : ℝ) / 4096 * Real.exp (x/2) := by
  have hp : 0 < seriesVal multiplier x 65 := by
    apply sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx j))
    have h : 0 < (multiplier 0 : ℝ) := by exact_mod_cast (by decide +kernel : 0 < multiplier 0)
    exact ⟨0, by simp, by simpa using h⟩
  have h : |seriesVal (productN (parityN n 0)) x 104 -
      seriesVal (productN (parityN n 1)) x 104| * 2^256 ≤
      (coeffN n 0 : ℝ) * seriesVal (productN seriesN) x 104 := by
    unfold seriesVal
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← sub_mul,abs_mul,abs_of_nonneg (pow_nonneg hx k),mul_right_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_le n k hn (mem_range.mp hk)) (pow_nonneg hx k)
  rw [product_val,product_val,product_val,← sub_mul,parity_val n hn,abs_mul,abs_mul,
    abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 4096)] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (series_le hx) hp.le) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs]

end Stage7C.Dyad
