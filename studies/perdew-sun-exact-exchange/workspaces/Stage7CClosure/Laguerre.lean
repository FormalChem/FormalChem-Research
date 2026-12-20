import Stage7CClosure.Coordinates
import Stage7CClosure.PolynomialData
import PerdewSunSchurPSD6.S6Laguerre

noncomputable section
namespace Stage7C
open Polynomial PerdewSunSchurPSD6

theorem recurrence_real {n j : ℕ} (hn : n ≤ 10) (hj : j ≤ n+2) :
    2 * (coeffN (n+2) j : ℝ) + ((n : ℝ)+1)*(2*n+3)*(coeffN n j : ℝ) =
      (4*(n : ℝ)+7)*(coeffN (n+1) j : ℝ) + 2*(previous n j : ℝ) := by
  have h := each_lt (each_lt recurrence_ok (show n < 11 by omega)) (show j < n+3 by omega)
  unfold recurrence at h
  rw [beq_iff_eq] at h
  exact_mod_cast h

theorem lag_coeff (n : ℕ) (hn : n ≤ 12) (j : ℕ) :
    (lag n).coeff j = (-1 : ℝ)^j * coeffN n j / 4096 := by
  by_cases hj : j ≤ n
  · match n with
    | 0 =>
      have hc : coeffN 0 0 = 4096 := by decide +kernel
      obtain rfl := Nat.eq_zero_of_le_zero hj
      norm_num [hc]
    | 1 =>
      have h0 : coeffN 1 0 = 6144 := by decide +kernel
      have h1 : coeffN 1 1 = 4096 := by decide +kernel
      interval_cases j <;> norm_num [h0, h1]
    | n+2 =>
      have hr := recurrence_real (by omega : n ≤ 10) hj
      have step : (X * lag (n+1)).coeff j =
          -((-1 : ℝ)^j * previous n j / 4096) := by
        cases j with
        | zero => simp [previous]
        | succ j =>
          rw [coeff_X_mul, lag_coeff (n+1) (by omega), pow_succ]
          simp only [previous, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
      rw [lag_step, sub_mul, coeff_sub, coeff_sub, coeff_C_mul, step, coeff_C_mul,
        lag_coeff (n+1) (by omega), lag_coeff n (by omega)]
      linear_combination -((-1 : ℝ)^j / 8192) * hr
  · rw [coeff_eq_zero_of_natDegree_lt ((lag_natDegree_le n).trans_lt (lt_of_not_ge hj))]
    simp [coeffN, hj]
termination_by n

theorem lag_abs_coeff (n : ℕ) (hn : n ≤ 12) (j : ℕ) :
    |(lag n).coeff j| = (coeffN n j : ℝ) / 4096 := by
  rw [lag_coeff n hn, abs_div, abs_mul, abs_pow]
  norm_num

theorem lag_cutoff {n : ℕ} (hn : n ≤ 6) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 10^9) :
    lagAbsPoly n x ≤ 10^74 := by
  unfold lagAbsPoly
  refine (Finset.sum_le_sum (g := fun _ => (10:ℝ)^72) fun j hj => ?_).trans ?_
  · have hj' := Finset.mem_range.mp hj
    rw [lag_abs_coeff n (by omega)]
    have hc : (coeffN n j : ℝ) ≤ 10^18 := by
      exact_mod_cast (of_decide_eq_true
        (each_lt (each_lt coeff_bound (show n < 13 by omega)) hj') : coeffN n j ≤ 10^18)
    have hp := (pow_le_pow_left₀ hx hu j).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10^9) (show j ≤ 6 by omega))
    exact (mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 4096))
      hp (by positivity) (by positivity)).trans (by norm_num)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h : ((n+1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show n+1 ≤ 7 by omega)
    exact (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 10^72)).trans (by norm_num)

end Stage7C
