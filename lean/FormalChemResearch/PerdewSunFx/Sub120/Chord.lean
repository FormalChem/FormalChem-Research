module

public import FormalChemResearch.PerdewSunFx.Sub120.SineSeries
public import Mathlib.Analysis.Convex.Deriv

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 900000

theorem deriv_Si (x : ℝ) : HasDerivAt Si (sinc x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_sinc.intervalIntegrable ..)
    continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_sinc.continuousAt

private theorem residual_bound {x : ℝ} (hx : 0 ≤ x) :
    |x*cos x - sin x| ≤ x^2/2 := by
  let f := fun t : ℝ => t*cos t - sin t
  have hd (t : ℝ) : HasDerivAt f (-t*sin t) t := by
    convert! (((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t)) using 1
    ring
  have hi : Continuous (fun t : ℝ => -t*sin t) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => hd t)
    (hi.intervalIntegrable _ _)
  simp only [f,zero_mul,sin_zero,sub_zero] at he
  rw [← he, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => -t*sin t) hx).trans ?_
  refine (intervalIntegral.integral_mono_on hx (hi.norm.intervalIntegrable ..)
    (continuous_id.intervalIntegrable ..) ?_).trans_eq ?_
  · intro t ht
    simp only [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg ht.1,id_eq]
    exact mul_le_of_le_one_right ht.1 (abs_sin_le_one _)
  · simp [integral_id]

private def second (x : ℝ) := (x*cos x - sin x)/x^2

private theorem deriv_sinc_pos {x : ℝ} (hx : 0 < x) : HasDerivAt sinc (second x) x := by
  have e : sinc =ᶠ[nhds x] (fun t => sin t / t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact sinc_of_ne_zero (ne_of_gt ht)
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  convert! (hasDerivAt_sin x).div (hasDerivAt_id' x) hx.ne' using 1
  unfold second
  ring

@[expose] def blend (t x y : ℝ) := (1-t)*x+t*y

private theorem upper_chord {a b t M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc 0 1)
    (hm : 0 ≤ M) (h : ∀ x ∈ Ioo a b, |second x| ≤ M) (s : ℝ) (hs : |s| ≤ 1) :
    s * (Si (blend t a b) - blend t (Si a) (Si b)) ≤ M*(b-a)^2/8 := by
  let f := fun x => s * Si x + M*x^2/2
  let g := fun x => s * sinc x + M*x
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    convert! ((deriv_Si x).const_mul s).add
      ((((hasDerivAt_id' x).pow 2).const_mul M).div_const 2) using 1
    unfold g
    ring
  have cv : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun x => (df x).continuousAt).continuousOn
      (fun x _ => (df x).hasDerivWithinAt) (f'' := fun x => s * second x + M)
    · rw [interior_Icc]
      intro x hx
      exact (((deriv_sinc_pos (ha.trans_lt hx.1)).const_mul s).add
        (show HasDerivAt (fun y => M*y) M x by simpa using (hasDerivAt_id' x).const_mul M)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have he : |s * second x| ≤ M := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (h x hx)
      linarith [(abs_le.mp he).1]
  have e := cv.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,f] at e
  unfold blend
  linarith only [e, mul_nonneg hm (sq_nonneg ((t-1/2)*(b-a)))]

theorem Si_chord {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc 0 1) :
    |Si (blend t a b) - blend t (Si a) (Si b)| ≤ (b-a)^2/16 ∧
    (0 < a → |Si (blend t a b) - blend t (Si a) (Si b)| ≤
      ((a+1)/a^2)*(b-a)^2/8) := by
  have abs_chord (M : ℝ) (hm : 0 ≤ M) (h : ∀ x ∈ Ioo a b, |second x| ≤ M) :
      |Si (blend t a b) - blend t (Si a) (Si b)| ≤ M*(b-a)^2/8 := by
    rw [abs_le]
    constructor
    · linarith only [upper_chord ha hab ht hm h (-1) (by norm_num)]
    · simpa using upper_chord ha hab ht hm h 1 (by norm_num)
  constructor
  · have h := abs_chord (1/2) (by norm_num) (by
      intro x hx
      have hp := ha.trans_lt hx.1
      rw [second, abs_div,abs_of_nonneg (sq_nonneg x),div_le_iff₀ (by positivity)]
      linarith only [residual_bound hp.le])
    exact h.trans_eq (by ring)
  · intro hp
    apply abs_chord _ (by positivity)
    intro x hx
    have hx' := hp.trans hx.1
    rw [second,abs_div,abs_of_nonneg (sq_nonneg x)]
    have e : |x*cos x - sin x| ≤ x+1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_sin_le_one _))
      rw [abs_mul,abs_of_pos hx']
      exact mul_le_of_le_one_right hx'.le (abs_cos_le_one _)
    refine (div_le_div_of_nonneg_right e (sq_nonneg _)).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1.le)
      (show 0 ≤ a*x+x+a by positivity)]

end
end FormalChemResearch.PerdewSunFx.Sub120
