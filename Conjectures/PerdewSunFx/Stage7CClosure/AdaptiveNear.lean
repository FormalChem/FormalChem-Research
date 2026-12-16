import Stage7CClosure.AdaptivePairs

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Full Dyad General
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

theorem scaled_diff {v x : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hv' : v ≤ 1) (l : ℕ) (hl : l ≤ 7) :
    |scaled x l v - scaled x l 1| ≤ lagZero (l+1)*(1-v) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc v 1) : HasDerivWithinAt (scaled x l)
      (General.slope x l s) (Set.Icc v 1) s :=
    (scaled_deriv x l hl (hv.trans_le hs.1)).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Set.Icc v 1) : ‖General.slope x l s‖ ≤ lagZero (l+1) := by
    have hp := (hv.trans_le hs.1).le
    have hn := mul_nonneg hp hx
    have hm := lag_majorant (l+1) (by omega) hn
    rw [Real.norm_eq_abs,General.slope,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hp _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one hp hs.2 (by linarith [(Nat.cast_nonneg (α := ℝ) l)])))
      (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (zero_cap _).1 (Real.exp_le_one_iff.mpr (by linarith only [hn]))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h hb
    (convex_Icc v 1) (Set.right_mem_Icc.mpr hv') (Set.left_mem_Icc.mpr hv')
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hv'),neg_sub] at hh

namespace Origin
open Signed

def atZero (n : ℕ) :=
  horner ⟨0,2^118⟩ (fun j => point (component (j%2) (coeffN n j) * 2^116)) 0 8

theorem near_zero : each (fun n => decide
    ((↑(coeffN n 0) : ℤ) * 4050 * 2^104 ≤ (atZero n).lo)) 8 = true := by
  decide +kernel

theorem lag_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/1024) (l : Fin 8) :
    4050/4096 * Dyad.lagZero l.val ≤ (lag l.val).eval x := by
  have h : Has ⟨0,2^118⟩ x := by norm_num [Has,Signed.val,unit]; constructor <;> linarith
  have hc (j : ℕ) : Has (point (component (j%2) (coeffN l.val j) * 2^116))
      ((lag l.val).coeff j) := by
    rw [← sign_eq _ _ (by omega)]
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [Signed.val,unit]; ring
  rw [Polynomial.eval_eq_sum_range' ((lag_natDegree_le l.val).trans_lt l.isLt),Finset.sum_range]
  have hp := (has_horner _ _ h hc 0 8).1
  simp only [Nat.zero_add] at hp
  refine le_trans ?_ hp
  have hd := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true (each_lt near_zero l.isLt))
  change _ ≤ val (atZero l.val).lo
  norm_num [Dyad.lagZero,Signed.val,unit] at hd ⊢
  linarith only [hd]

end Origin

theorem raised (l : ℕ) (hl : l ≤ 7) : lagZero (l+1) ≤ lagZero l * 9 := by
  have hc : each (fun k => decide (coeffN (k+1) 0 ≤ coeffN k 0 * 9)) 8 = true := by decide +kernel
  have h := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true (each_lt hc (show l < 8 by omega)))
  push_cast at h
  unfold lagZero
  linarith

theorem local_var {x v : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/1024)
    (hv : 0 < v) (hv' : v ≤ 1) (hd : 1-v ≤ 1/1000) (l : ℕ) (hl : l ≤ 7) :
    |scaled x l v - lagZero l| ≤ lagZero l/25 := by
  have he : |scaled x l v - scaled x l 1| ≤ lagZero l*9*(1/1000) :=
    (scaled_diff hx hv hv' l hl).trans
      (mul_le_mul (raised l hl) hd (sub_nonneg.mpr hv') (by have := (zero_cap l).1; positivity))
  have hp := (zero_cap l).1
  have hm : scaled x l 1 ≤ lagZero l := by
    rw [scaled,Real.one_rpow,one_mul,one_mul]
    refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (lag_majorant l (by omega) hx)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr (by linarith))
  have hb : 4050/4096 * lagZero l * (1-1/1024) ≤ scaled x l 1 := by
    rw [scaled,Real.one_rpow,one_mul,one_mul]
    exact mul_le_mul (Origin.lag_lower hx hx' ⟨l,by omega⟩)
      (by linarith [Real.add_one_le_exp (-x)]) (by norm_num)
      ((show 0 ≤ 4050/4096 * lagZero l by positivity).trans (Origin.lag_lower hx hx' ⟨l,by omega⟩))
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,hb,hm,hp]

def base1 (t : ℝ) (i : Fin 8) (j : EI) :=
  lagZero (j.2.val+1)*s6Pi32 (rateE j.1)*(rateE j.1/rateE i)*t^2*t^3

theorem slope_error {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5000) (hu : 0 < u)
    (hx : t*u ≤ 1/1000) (i : Fin 8) (j : EI) :
    |slopeTerm t u i j - base1 t i j| ≤ base1 t i j / 25 := by
  let p := rateE i
  let q := rateE j.1*t^2
  let v := p/(p+q)
  have hp : 0 < p := certificate.p_pos i
  have hr : 0 < rateE j.1 := certificate.p_pos j.1
  have hq : 0 < q := by unfold q; positivity
  have hv : 0 < v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hd : 1-v ≤ 1/1000 := by
    rw [show 1-v = q/(p+q) by unfold v; field_simp; ring]
    refine (div_le_div_of_nonneg_left hq.le hp (le_add_of_nonneg_right hq.le)).trans ?_
    rw [show q/p = rateE j.1/rateE i*t^2 by unfold p q; ring]
    exact tiny ht ht' i j.1
  have hx' : q*u^2 ≤ 1/1024 := by
    rw [show q*u^2 = rateE j.1*(t*u)^2 by unfold q; ring]
    exact (mul_le_mul (rateE_range j.1).2 (pow_le_pow_left₀ (mul_pos ht hu).le hx 2)
      (by positivity) (by norm_num)).trans (by norm_num)
  have he : slopeTerm t u i j = (q/p)*(s6Pi32 q * scaled (q*u^2) (j.2.val+1) v) := by
    rw [scaled_eq hq hv,slopeTerm,hermitePair6,pow_one,add_comm 1,pow_succ v j.2.val]
    change q/(p+q)*v^j.2.val * hermiteSingle6 (p*q/(p+q)) _ _ = _
    rw [mul_div_right_comm p q]
    unfold v
    field_simp
  have hb : base1 t i j = (q/p)*(s6Pi32 q * lagZero (j.2.val+1)) := by
    rw [base1,show s6Pi32 q = t^3*s6Pi32 (rateE j.1) from s6Pi32_mul_sq hr ht]
    unfold q p
    ring
  rw [he,hb,← mul_sub,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < q/p),
    abs_mul,abs_of_nonneg (s6Pi32_nonneg hq.le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (local_var (by positivity) hx' hv hv' hd _ (by omega)) (s6Pi32_nonneg hq.le))
    (by positivity : 0 ≤ q/p)).trans_eq (by ring)

end Stage7C.Adaptive
