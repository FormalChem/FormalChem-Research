import Stage7CClosure.FullGaussian

noncomputable section
namespace Stage7C.General
open PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The scaled Laguerre polynomial differentiates into the next order. -/
theorem raise_order (l : ℕ) (hl : l ≤ 6) (x : ℝ) :
    ((l:ℝ)+3/2-x)*(lag l).eval x + x*(Polynomial.derivative (lag l)).eval x =
      (lag (l+1)).eval x := by
  interval_cases l <;> norm_num [lag,lagPair,Polynomial.derivative_mul] <;> ring

def scaled (x : ℝ) (l : ℕ) (v : ℝ) :=
  v^((l:ℝ)+3/2) * (lag l).eval (v*x) * Real.exp (-(v*x))

def slope (x : ℝ) (l : ℕ) (v : ℝ) :=
  v^((l:ℝ)+3/2-1) * (lag (l+1)).eval (v*x) * Real.exp (-(v*x))

theorem scaled_deriv (x : ℝ) (l : ℕ) (hl : l ≤ 6) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (scaled x l) (slope x l v) v := by
  have h : HasDerivAt (fun z : ℝ => z*x) x v := by
    simpa using (hasDerivAt_id' v).mul_const x
  have e := ((Real.hasDerivAt_rpow_const (p := (l:ℝ)+3/2) (Or.inl hv.ne')).mul
    (((lag l).hasDerivAt _).comp v h)).mul h.neg.exp
  refine e.congr_deriv ?_
  simp only [Pi.mul_apply,Pi.neg_apply,Function.comp_apply,slope,← raise_order l hl,Real.rpow_sub_one hv.ne']
  field_simp
  ring

theorem scaled_diff {v x : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hv' : v ≤ 1) (l : ℕ) (hl : l ≤ 6) :
    |scaled x l v - scaled x l 1| ≤ lagZero (l+1)*(1-v) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc v 1) : HasDerivWithinAt (scaled x l)
      (slope x l s) (Set.Icc v 1) s :=
    (scaled_deriv x l hl (hv.trans_le hs.1)).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Set.Icc v 1) : ‖slope x l s‖ ≤ lagZero (l+1) := by
    have hp := (hv.trans_le hs.1).le
    have hn := mul_nonneg hp hx
    have hm := lag_majorant (l+1) (by omega) hn
    rw [Real.norm_eq_abs,slope,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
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

theorem scaled_eq {q v : ℝ} (hq : 0 < q) (hv : 0 < v) (l : ℕ) (u : ℝ) :
    s6Pi32 q * scaled (q*u^2) l v = v^l * hermiteSingle6 (v*q) l u := by
  rw [scaled,hermiteSingle6,s6Pi32,Real.rpow_add hv,Real.rpow_natCast,
    mul_div_assoc,Real.mul_rpow hv.le (by positivity),mul_assoc v q]
  ring

theorem next_lag (l : ℕ) (hl : l ≤ 6) : lagZero (l+1) ≤ lagZero l * 8 := by
  have hc : each (fun k => decide (coeffN (k+1) 0 ≤ coeffN k 0 * 8)) 7 = true := by decide +kernel
  have h := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true (each_lt hc (show l < 7 by omega)))
  push_cast at h
  unfold lagZero
  linarith

theorem vary_rate {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u : ℝ) (l : ℕ) (hl : l ≤ 6) :
    |hermitePair6 p q 0 l u - hermiteSingle6 q l u| ≤
      lagZero l * s6Pi32 q * (8 * (q/(p+q))) := by
  have h : 0 < p/(p+q) := by positivity
  have h' : p/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hz := mul_le_mul_of_nonneg_left (scaled_diff (x := q*u^2) (by positivity) h h' l hl)
    (s6Pi32_nonneg hq.le)
  rw [← abs_of_nonneg (s6Pi32_nonneg hq.le),← abs_mul,mul_sub,
    scaled_eq hq h,scaled_eq hq zero_lt_one,one_mul,one_pow,one_mul,
    abs_of_nonneg (s6Pi32_nonneg hq.le)] at hz
  rw [hermitePair6,pow_zero,one_mul,zero_add,mul_div_right_comm p q]
  refine hz.trans ?_
  rw [show 1-p/(p+q) = q/(p+q) by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (next_lag l hl)
    (show 0 ≤ q/(p+q) by positivity)) (s6Pi32_nonneg hq.le)]

end Stage7C.General
