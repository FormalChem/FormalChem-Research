import Stage7CClosure.SignedContact
import Stage7CClosure.RefinedGaussian

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD6 Signed
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- On the small argument interval the Laguerre polynomial stays close
to its constant term. All polynomial coefficients are checked integers. -/
def atZero (n : ℕ) :=
  horner ⟨0,5*2^114⟩ (fun j => point (component (j%2) (coeffN n j) * 2^116)) 0 7

theorem near_zero : each (fun n => decide
    ((↑(coeffN n 0) : ℤ) * 4091 * 2^104 ≤ (atZero n).lo)) 7 = true := by
  decide +kernel

theorem lag_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 5/16384) (l : Fin 7) :
    4091/4096 * Dyad.lagZero l.val ≤ (lag l.val).eval x := by
  have h : Has ⟨0,5*2^114⟩ x := by norm_num [Has,val,unit]; constructor <;> linarith
  have hc (j : ℕ) : Has (point (component (j%2) (coeffN l.val j) * 2^116))
      ((lag l.val).coeff j) := by
    rw [← sign_eq _ _ (by omega)]
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]; ring
  rw [Polynomial.eval_eq_sum_range' ((lag_natDegree_le l.val).trans_lt l.isLt),Finset.sum_range]
  have hp := (has_horner _ _ h hc 0 7).1
  simp only [Nat.zero_add] at hp
  refine le_trans ?_ hp
  have hd := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true (each_lt near_zero l.isLt))
  change _ ≤ val (atZero l.val).lo
  norm_num [Dyad.lagZero,val,unit] at hd ⊢
  linarith only [hd]

theorem pref_mono {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : s6Pi32 p ≤ s6Pi32 q :=
  Real.rpow_le_rpow (div_nonneg hp Real.pi_pos.le)
    (div_le_div_of_nonneg_right h Real.pi_pos.le) (by norm_num)

theorem single_upper {p q u : ℝ} (hp : 0 < p) (hq : p ≤ q) {n : ℕ} (hn : n ≤ 12) :
    |hermiteSingle6 p n u| ≤ Dyad.lagZero n * s6Pi32 q := by
  refine (Dyad.single_le hp u hn).trans (mul_le_mul_of_nonneg_left ?_ (Dyad.zero_cap n).1)
  exact (mul_le_of_le_one_right (s6Pi32_nonneg hp.le)
    (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))).trans (pref_mono hp.le hq)

theorem leading {p q w u : ℝ} (hq : 0 < q) (ha : q*(99999/100000)^2 ≤ p)
    (hb : p ≤ q) (hu : q*u^2 ≤ 5/16384) (hw : 99999/100000 ≤ w) (hw' : w ≤ 1) (l : Fin 7) :
    |w^l.val * hermiteSingle6 p l.val u - Dyad.lagZero l.val * s6Pi32 q| ≤
      Dyad.lagZero l.val * s6Pi32 q * (1/512) := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) ha
  have hn : 0 ≤ w := le_trans (by norm_num) hw
  have hz := (Dyad.zero_cap l.val).1
  have hf := s6Pi32_nonneg hq.le
  have hx := (mul_le_mul_of_nonneg_right hb (sq_nonneg u)).trans hu
  have he : 1-5/16384 ≤ Real.exp (-(p*u^2)) :=
    le_trans (by linarith only [hx]) (Real.add_one_le_exp _)
  have hm := pref_mono (by positivity) ha
  rw [s6Pi32_mul_sq hq (by norm_num)] at hm
  have hv := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99999/100000) (by norm_num)
    (by omega : l.val ≤ 6)).trans (pow_le_pow_left₀ (by norm_num) hw _)
  have hl := lag_lower (by positivity) hx l
  have hlow := mul_le_mul hv (mul_le_mul (mul_le_mul hm hl (by positivity)
    (s6Pi32_nonneg hp.le)) he (by norm_num) (mul_nonneg (s6Pi32_nonneg hp.le)
      (le_trans (by positivity) hl))) (by positivity) (by positivity)
  have hhi := mul_le_mul (pow_le_one₀ (n := l.val) hn hw')
    ((le_abs_self _).trans (single_upper (u := u) hp hb (by omega : l.val ≤ 12)))
    (show 0 ≤ hermiteSingle6 p l.val u from
      mul_nonneg (mul_nonneg (s6Pi32_nonneg hp.le) (le_trans (by positivity) hl)) (Real.exp_pos _).le)
    zero_le_one
  change _ ≤ w^l.val * hermiteSingle6 p l.val u at hlow
  apply abs_le.mpr
  constructor <;> linarith only [hlow,hhi,mul_nonneg hz hf]

def weight (k : ℕ) : ℝ := if k = 0 then 1/512 else (1/800000)^k

theorem pair_error {p q u : ℝ} (hp : 1/25 ≤ p) (hq : 0 < q) (hq' : q ≤ 800*(1/2^17)^2)
    (hu : q*u^2 ≤ 5/16384) (k l : Fin 7) :
    |hermitePair6 p q k.val l.val u -
      (if k.val = 0 then Dyad.lagZero l.val * s6Pi32 q else 0)| ≤
        Dyad.lagZero (k.val+l.val) * s6Pi32 q * weight k.val := by
  have hp' : 0 < p := by linarith
  have hr : q/(p+q) ≤ 1/800000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hw : 99999/100000 ≤ p/(p+q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hw' : p/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hq1 : p*q/(p+q) ≤ q := by rw [mul_div_right_comm]; exact mul_le_of_le_one_left hq.le hw'
  unfold hermitePair6 weight
  by_cases h : k.val = 0
  · simp only [h,ite_true,pow_zero,one_mul,zero_add]
    apply leading hq _ hq1 hu hw hw'
    rw [mul_div_right_comm,mul_comm q]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hw) hq.le
  · simp only [ite_eq_right h,sub_zero,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (q/(p+q))^k.val * (p/(p+q))^l.val)]
    rw [mul_comm _ ((1/800000:ℝ)^k.val)]
    refine mul_le_mul ?_ (single_upper (by positivity) hq1 (by omega)) (abs_nonneg _) (by norm_num)
    refine (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) hw')).trans ?_
    exact pow_le_pow_left₀ (by positivity) hr _

end Stage7C.Full
