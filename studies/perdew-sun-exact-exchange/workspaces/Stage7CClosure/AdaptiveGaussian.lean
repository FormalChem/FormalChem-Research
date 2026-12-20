import Stage7CClosure.GeneralHermite

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Dyad General
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The scaled Laguerre polynomial differentiates into the next order. -/
theorem raise_order (l : ℕ) (hl : l ≤ 7) (x : ℝ) :
    ((l:ℝ)+3/2-x)*(lag l).eval x + x*(Polynomial.derivative (lag l)).eval x =
      (lag (l+1)).eval x := by
  interval_cases l <;> norm_num [lag,lagPair,Polynomial.derivative_mul] <;> ring

theorem scaled_deriv (x : ℝ) (l : ℕ) (hl : l ≤ 7) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (scaled x l) (General.slope x l v) v := by
  have h : HasDerivAt (fun z : ℝ => z*x) x v := by
    simpa using (hasDerivAt_id' v).mul_const x
  have e := ((Real.hasDerivAt_rpow_const (p := (l:ℝ)+3/2) (Or.inl hv.ne')).mul
    (((lag l).hasDerivAt _).comp v h)).mul h.neg.exp
  refine e.congr_deriv ?_
  simp only [Pi.mul_apply,Pi.neg_apply,Function.comp_apply,General.slope,← raise_order l hl,Real.rpow_sub_one hv.ne']
  field_simp
  ring

/-- The first two left orders have cancelling first derivatives at v = 1.
The remaining derivative carries the factor 1/v-1, uniformly in x. -/
def together (x : ℝ) (l : ℕ) (v : ℝ) :=
  scaled x l v + (v⁻¹-1)*scaled x (l+1) v

theorem together_deriv (x : ℝ) (l : ℕ) (hl : l ≤ 6) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (together x l) ((v⁻¹-1)*General.slope x (l+1) v) v := by
  have he : General.slope x l v = scaled x (l+1) v / v^2 := by
    rw [General.slope,scaled,Nat.cast_add,Nat.cast_one,show (l:ℝ)+1+3/2 = (l+3/2-1)+2 by ring,
      Real.rpow_add hv,Real.rpow_two]
    field_simp
  have hi := ((hasDerivAt_id' v).inv hv.ne').sub_const 1
  refine ((scaled_deriv x l (by omega) hv).add
    (hi.mul (scaled_deriv x (l+1) (by omega) hv))).congr_deriv ?_
  simp only [he,Pi.inv_apply]
  field_simp
  ring

theorem together_diff {v x : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hv' : v ≤ 1)
    (l : ℕ) (hl : l ≤ 6) :
    |together x l v - together x l 1| ≤ lagZero (l+2)*(v⁻¹-1)*(1-v) := by
  have h (s : ℝ) (hs : s ∈ Set.Icc v 1) : HasDerivWithinAt (together x l)
      ((s⁻¹-1)*General.slope x (l+1) s) (Set.Icc v 1) s :=
    (together_deriv x l hl (hv.trans_le hs.1)).hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Set.Icc v 1) :
      ‖(s⁻¹-1)*General.slope x (l+1) s‖ ≤ lagZero (l+2)*(v⁻¹-1) := by
    have hp := hv.trans_le hs.1
    have hn := mul_nonneg hp.le hx
    have hm := lag_majorant (l+2) (by omega) hn
    have hh : 0 ≤ s⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr hs.2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh,mul_comm]
    refine mul_le_mul ?_ (sub_le_sub (inv_anti₀ hv hs.1) le_rfl) hh (zero_cap _).1
    rw [General.slope,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one hp.le hs.2 (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) l)]))) (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (zero_cap _).1 (Real.exp_le_one_iff.mpr (by linarith only [hn]))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h hb
    (convex_Icc v 1) (Set.right_mem_Icc.mpr hv') (Set.left_mem_Icc.mpr hv')
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hv'),neg_sub] at hh

theorem double_cap (l : ℕ) (hl : l ≤ 6) : lagZero (l+2) ≤ lagZero l*64 := by
  have hc : each (fun k => decide (coeffN (k+2) 0 ≤ coeffN k 0 * 64)) 7 = true := by decide +kernel
  have h := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true (each_lt hc (show l < 7 by omega)))
  push_cast at h
  unfold lagZero
  linarith

theorem two_orders {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u : ℝ) (l : ℕ) (hl : l ≤ 6) :
    |hermitePair6 p q 0 l u + hermitePair6 p q 1 l u - hermiteSingle6 q l u| ≤
      lagZero l * s6Pi32 q * 64 * (q/p)^2 := by
  let v := p/(p+q)
  have h : 0 < v := by unfold v; positivity
  have h' : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi : v⁻¹-1 = q/p := by unfold v; field_simp; ring
  have hz := mul_le_mul_of_nonneg_left (together_diff (x := q*u^2) (by positivity) h h' l hl)
    (s6Pi32_nonneg hq.le)
  rw [← abs_of_nonneg (s6Pi32_nonneg hq.le),← abs_mul,mul_sub,
    together,together,inv_one,sub_self,zero_mul,add_zero,mul_add,mul_left_comm (s6Pi32 q) (v⁻¹-1),
    scaled_eq hq h,scaled_eq hq h,scaled_eq hq zero_lt_one,one_mul,one_pow,
    abs_of_nonneg (s6Pi32_nonneg hq.le),hi] at hz
  have hv : 1-v ≤ q/p := by
    rw [show 1-v = q/(p+q) by unfold v; field_simp; ring]
    exact div_le_div_of_nonneg_left hq.le hp (le_add_of_nonneg_right hq.le)
  refine le_trans (le_of_eq ?_) (hz.trans ?_)
  · rw [hermitePair6,hermitePair6,pow_zero,pow_one,one_mul,zero_add,add_comm 1 l,
      mul_div_right_comm p q,pow_succ]
    unfold v
    field_simp
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (double_cap l hl) (by positivity : 0 ≤ q/p))
      hv (sub_nonneg.mpr h') (by have := (zero_cap l).1; positivity)) (s6Pi32_nonneg hq.le)).trans_eq ?_
    ring

end Stage7C.Adaptive
