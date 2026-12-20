import Stage7CClosure.AdaptiveGaussian

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Dyad General
set_option maxHeartbeats 1200000

/-- Compare with a quadratic tangent at the right endpoint. -/
theorem tangent_bound {v K : ℝ} {f g : ℝ → ℝ} (hv : v ≤ 1)
    (hd : ∀ s ∈ Set.Icc v 1, HasDerivAt f (g s) s)
    (hb : ∀ s ∈ Set.Icc v 1, |g s| ≤ K*(1-s)) :
    |f v - f 1| ≤ K*(1-v)^2/2 := by
  have bound (a : ℝ) (ha : |a| = 1) : a * (f v - f 1) ≤ K*(1-v)^2/2 := by
    let F := fun s => a*f s - K*(1-s)^2/2
    let G := fun s => a*g s + K*(1-s)
    have h (s) (hs : s ∈ Set.Icc v 1) : HasDerivAt F (G s) s := by
      refine (((hd s hs).const_mul a).sub
        (((((hasDerivAt_id' s).const_sub 1).pow 2).const_mul K).div_const 2)).congr_deriv ?_
      unfold G
      ring
    have hm : MonotoneOn F (Set.Icc v 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc v 1)
        (fun s hs => (h s hs).continuousAt.continuousWithinAt)
        (fun s hs => (h s (interior_subset hs)).hasDerivWithinAt) ?_
      intro s hs
      have hc := neg_abs_le (a*g s)
      rw [abs_mul,ha,one_mul] at hc
      unfold G
      linarith only [hc,hb s (interior_subset hs)]
    have he := hm (Set.left_mem_Icc.mpr hv) (Set.right_mem_Icc.mpr hv) hv
    unfold F at he
    linarith only [he]
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by norm_num)],by simpa using bound 1 abs_one⟩

theorem together_tangent {v x : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hv' : v ≤ 1)
    (l : ℕ) (hl : l ≤ 6) :
    |together x l v - together x l 1| ≤ lagZero (l+2)/v*(1-v)^2/2 := by
  refine tangent_bound (g := fun s => (s⁻¹-1)*General.slope x (l+1) s)
    hv' (fun s hs => together_deriv x l hl (hv.trans_le hs.1)) ?_
  intro s hs
  have hp := hv.trans_le hs.1
  have hn := mul_nonneg hp.le hx
  have hm := lag_majorant (l+2) (by omega) hn
  have hh : 0 ≤ s⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr hs.2)
  have hg : s⁻¹ - 1 ≤ (1-s)/v := by
    rw [show s⁻¹ - 1 = (1-s)/s by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hs.2) hv hs.1
  rw [abs_mul,abs_of_nonneg hh,mul_comm,div_mul_eq_mul_div,mul_div_assoc]
  refine mul_le_mul ?_ hg hh (zero_cap _).1
  rw [General.slope,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hp.le hs.2 (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) l)])))
    (Real.exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_of_le_one_right (zero_cap _).1 (Real.exp_le_one_iff.mpr (by linarith only [hn]))

theorem two_orders_tangent {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u : ℝ) (l : ℕ) (hl : l ≤ 6) :
    |hermitePair6 p q 0 l u + hermitePair6 p q 1 l u - hermiteSingle6 q l u| ≤
      lagZero (l+2) * s6Pi32 q / 2 * (q/p)^2 := by
  let v := p/(p+q)
  have h : 0 < v := by unfold v; positivity
  have h' : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi : v⁻¹-1 = q/p := by unfold v; field_simp; ring
  have hz := mul_le_mul_of_nonneg_left (together_tangent (x := q*u^2) (by positivity) h h' l hl)
    (s6Pi32_nonneg hq.le)
  rw [← abs_of_nonneg (s6Pi32_nonneg hq.le),← abs_mul,mul_sub,
    together,together,inv_one,sub_self,zero_mul,add_zero,mul_add,mul_left_comm (s6Pi32 q) (v⁻¹-1),
    scaled_eq hq h,scaled_eq hq h,scaled_eq hq zero_lt_one,one_mul,one_pow,
    abs_of_nonneg (s6Pi32_nonneg hq.le),hi] at hz
  refine le_trans (le_of_eq ?_) (hz.trans ?_)
  · rw [hermitePair6,hermitePair6,pow_zero,pow_one,one_mul,zero_add,add_comm 1 l,
      mul_div_right_comm p q,pow_succ]
    unfold v
    field_simp
  · have hc := (zero_cap (l+2)).1
    have he := s6Pi32_nonneg hq.le
    rw [← hi]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
      (by positivity : 0 ≤ lagZero (l+2) * s6Pi32 q / 2 * (v⁻¹-1)^2) h')
    field_simp

end Stage7C.Adaptive
