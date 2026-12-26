module

public import FormalChemResearch.Morse8GlobalMin.Full.Moment

@[expose] public section


namespace Morse8
set_option maxHeartbeats 1400000

/-- A one-sided second derivative bound suffices. The two endpoint
values may be rounded down independently. -/
theorem marginal_floor {a b x L U C : ℝ} {f g h : ℝ → ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ∀ y ∈ Set.Ioo a b, HasDerivAt f (g y) y)
    (hh : ∀ y ∈ Set.Ioo a b, HasDerivAt g (h y) y)
    (hc : ∀ y ∈ Set.Ioo a b, h y ≤ C) (hl : L ≤ f a) (hu : U ≤ f b) :
    min L U-max 0 C*(b-a)^2/8 ≤ f x := by
  let c := max 0 C
  let F := fun y => f y - c/2*(y-a)*(y-b)
  have H : ConcaveOn ℝ (Set.Icc a b) F := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := fun y => g y-(c/2*(y-b)+c/2*(y-a)))
      (f'' := fun y => h y-c) (convex_Icc a b) (hf.sub (by fun_prop)) ?_ ?_ ?_
    · rw [interior_Icc]
      intro y hy
      have ha := (hasDerivAt_id' y).sub_const a
      have hb := (hasDerivAt_id' y).sub_const b
      apply HasDerivAt.hasDerivWithinAt
      simpa only [mul_one] using! (hg y hy).sub ((ha.const_mul (c/2)).mul hb)
    · rw [interior_Icc]
      intro y hy
      apply HasDerivAt.hasDerivWithinAt
      have ha := ((hasDerivAt_id' y).sub_const a).const_mul (c/2)
      have hb := ((hasDerivAt_id' y).sub_const b).const_mul (c/2)
      simpa only [mul_one,add_halves] using! (hh y hy).sub (hb.add ha)
    · rw [interior_Icc]
      exact fun y hy => sub_nonpos.mpr ((hc y hy).trans (le_max_right _ _))
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hu' : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
  have ha := sub_pos.mpr hab
  have ht : u+v = 1 := by unfold u v; field_simp; ring
  have he : u*a+v*b = x := by unfold u v; field_simp; ring
  have hl' := H.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hu' hv ht
  simp only [smul_eq_mul,he,F,sub_self,mul_zero,zero_mul,sub_zero] at hl'
  have hm : min L U ≤ u*f a + v*f b := by
    have h₁ := mul_le_mul_of_nonneg_left ((min_le_left L U).trans hl) hu'
    have h₂ := mul_le_mul_of_nonneg_left ((min_le_right L U).trans hu) hv
    linarith only [h₁,h₂,congrArg (fun t => t*min L U) ht]
  change min L U-c*(b-a)^2/8 ≤ f x
  linarith only [hl',hm,mul_nonneg (show 0 ≤ c from le_max_left _ _) (sq_nonneg (2*x-a-b))]

theorem square_curvature {f g : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g c x) :
    HasDerivAt (fun y => 2*f y*g y) (2*((g x)^2+f x*c)) x := by
  convert (hf.const_mul 2).mul hg using 1
  ring

end Morse8
