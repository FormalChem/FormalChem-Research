module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DSeparationAndWitness

@[expose] public section

set_option synthInstance.maxSize 100000

open LJ2DSeparationAndWitness Set
namespace MorseAnd2DLJ.Curvature
noncomputable section

def g (x : ℝ) := 6 / x^4 - 6 / x^7

theorem first {x : ℝ} (hx : 0 < x) : HasDerivAt ljPair (g x) x := by
  have hi := (hasDerivAt_id' x).inv hx.ne'
  convert (hi.pow 6).sub ((hi.pow 3).const_mul 2) using 1
  · rfl
  simp only [Pi.inv_apply, Nat.reduceSub, inv_pow]
  unfold g
  field_simp
  ring

theorem second {x : ℝ} (hx : 0 < x) :
    HasDerivAt g (42 / x^8 - 24 / x^5) x := by
  have hi := hasDerivAt_id' x
  convert (((hi.pow 4).inv (by simp only [Pi.pow_apply]; positivity)).const_mul 6).sub
    (((hi.pow 7).inv (by simp only [Pi.pow_apply]; positivity)).const_mul 6) using 1
  · funext y
    simp [g, div_eq_mul_inv]
  · simp only [Pi.pow_apply]
    field_simp
    ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Curvature_mid {s : Set ℝ} (hs : Convex ℝ s) (pos : ∀ x ∈ s, 0 < x)
    (k : ℝ) (bound : ∀ x ∈ s, 2*k ≤ 42 / x^8 - 24 / x^5)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    2 * ljPair ((a+b)/2) + k/2*(a-b)^2 ≤ ljPair a + ljPair b := by
  let f := fun x => ljPair x - k*x^2
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x - 2*k*x) x := by
    convert (first hx).sub (((hasDerivAt_id' x).pow 2).const_mul k) using 1
    ring
  have dd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (deriv f) (42 / x^8 - 24 / x^5 - 2*k) x := by
    have h : HasDerivAt (fun y => g y - 2*k*y) (42 / x^8 - 24 / x^5 - 2*k) x := by
      convert (second hx).sub ((hasDerivAt_id' x).const_mul (2*k)) using 1
      ring
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy using (d y hy).deriv
  have cv : ConvexOn ℝ s f := by
    apply convexOn_of_deriv2_nonneg' hs
    · exact fun x h => (d x (pos x h)).differentiableAt.differentiableWithinAt
    · exact fun x h => (dd x (pos x h)).differentiableAt.differentiableWithinAt
    · intro x h
      rw [Function.iterate_succ_apply, Function.iterate_one, (dd x (pos x h)).deriv]
      exact sub_nonneg.mpr (bound x h)
  have h := cv.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, f, show 1/2*a+1/2*b = (a+b)/2 by ring] at h
  linarith

abbrev band := Icc (95/100:ℝ) (1062/1000)

theorem short {a b : ℝ} (ha : a ∈ band) (hb : b ∈ band) :
    2 * ljPair ((a+b)/2) + 3/2*(a-b)^2 ≤ ljPair a + ljPair b := by
  refine _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Curvature_mid (s := band) (convex_Icc _ _) (fun x h => by linarith [h.1]) 3 ?_ ha hb
  intro x h
  have hx : 0 < x := by linarith [h.1]
  have h3 := pow_le_pow_left₀ hx.le h.2 3
  have h8 := pow_le_pow_left₀ hx.le h.2 8
  field_simp
  linarith

theorem long {a b : ℝ} (ha : 26/10 ≤ a) (hb : 26/10 ≤ b) :
    2 * ljPair ((a+b)/2) + (-1/8)/2*(a-b)^2 ≤ ljPair a + ljPair b := by
  refine _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Curvature_mid (s := Ici (26/10)) (convex_Ici _) (fun x h => by simp at h; linarith) (-1/8) ?_ ha hb
  intro x h
  change 26/10 ≤ x at h
  have hx : 0 < x := by linarith
  have u : 24/x^5 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) h 5]
  linarith [show 0 ≤ 42/x^8 by positivity]

theorem cost {a b : ℝ} (ha : 26/10 ≤ a) (hab : a ≤ b) :
    ljPair b ≤ ljPair a + (b-a)/5 := by
  rcases hab.eq_or_lt with e|hlt
  · simp [e]
  have d : DifferentiableOn ℝ ljPair (Icc a b) :=
    fun x h => (first (show 0 < x by linarith [h.1])).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope ljPair hlt d.continuousOn (d.mono Ioo_subset_Icc_self)
  have h : 26/10 ≤ x := ha.trans hx.1.le
  have p : 0 < x := by linarith
  rw [(first p).deriv, g, eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have u : 6/x^4 ≤ 1/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) h 4]
  have v : 6/x^4 - 6/x^7 ≤ 1/5 := by linarith [show 0 ≤ 6/x^7 by positivity]
  linarith [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr hab)]
end
end MorseAnd2DLJ.Curvature
