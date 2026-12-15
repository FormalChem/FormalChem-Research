import Stage7CClosure.Weights
import Stage7CClosure.Laguerre
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem exp_cut {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((27 / 10 : ℝ)^n)⁻¹ := by
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  exact (pow_le_pow_left₀ (by norm_num)
    (show (27 / 10 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) n).trans
    (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr h)

theorem rate_decay (i : Fin 14) (hi : i ≠ 0) :
    rateY i ^ 2 * Real.exp (-(rateY i - rateY 0) * 768) ≤ 1 / 10^12 := by
  have hl := (rateY_range i hi).1
  have ha : 24 ≤ rateY i * 768 := by linarith
  have he := pow_mul_exp_antitoneOn 2 (show (2 : ℕ) ≤ (24:ℝ) by norm_num)
    (show ((2 : ℕ) : ℝ) ≤ rateY i * 768 by norm_num; linarith) ha
  dsimp only at he
  have aux : rateY i ^ 2 * Real.exp (-(rateY i - rateY 0) * 768) ≤
      (1 / 32 : ℝ)^2 * Real.exp (-21) := by
    rw [rateY_zero]
    have eq (x : ℝ) : x ^ 2 * Real.exp (-(x - 1/256) * 768) =
        (x*768)^2 * Real.exp (-(x*768)) * (Real.exp 3 / 768^2) := by
      rw [show -(x-1/256)*768 = -(x*768)+3 by ring, Real.exp_add]
      ring
    rw [show (-21:ℝ) = -(1/32-1/256)*768 by norm_num, eq, eq,
        show (1/32:ℝ)*768 = 24 by norm_num]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  refine aux.trans ((mul_le_mul_of_nonneg_left
    (exp_cut (n := 21) (by norm_num : ((21:ℕ):ℝ) ≤ 21))
      (by positivity : (0 : ℝ) ≤ (1/32)^2)).trans ?_)
  norm_num

theorem pi32_small (i : Fin 8) : s6Pi32 (rateE i) ≤ 10^6 := by
  have h : 0 ≤ rateE i / Real.pi := div_nonneg (certificate.p_pos i).le Real.pi_pos.le
  have h' : rateE i / Real.pi ≤ 1000 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [(rateE_range i).2, Real.pi_gt_three])
  unfold s6Pi32
  refine (Real.rpow_le_rpow h h' (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1000)
    (by norm_num : (3/2:ℝ) ≤ (2:ℕ))).trans ?_
  rw [Real.rpow_natCast]
  norm_num

set_option exponentiation.threshold 512 in
theorem herm_charge_entry (b : Fin certificate.nBE) (i : Fin 8) (k : Fin 7) :
    cBlockAbsWeight (certificate.E b) (some (i,k)) none * s6Pi32 (rateE i) *
      lagAbsPoly k.val (rateE i * 768^2) * Real.exp (-(rateE i * 768^2 / 2)) ≤ 1 / 10^30 := by
  have hl := rateE_range i
  have hx : 0 ≤ rateE i * 768^2 := by linarith
  have hm := lag_cutoff (show k.val ≤ 6 by omega) hx (by linarith)
  have he := exp_cut (n := 300) (x := rateE i * 768^2 / 2) (by norm_num; linarith)
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul (e_weight b (i,k)) (pi32_small i)
      (s6Pi32_nonneg (certificate.p_pos i).le) (by norm_num))
    hm (lagAbsPoly_nonneg _ hx) (by norm_num)) he (Real.exp_pos _).le (by norm_num)).trans ?_
  norm_num

end Stage7C
