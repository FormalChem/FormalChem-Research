module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearNear
public import FormalChemResearch.UniversalIonization.Neutrality.Scales

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Refined
open OAI.CoulombAtom MeasureTheory Slater Universal RealHamiltonian RadialIMS
open scoped Real
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {Z m : ℕ} {t b a w : ℝ} {F : fermionGraph (m+1)}

-- The removed density is nonnegative and has mass exactly N - Z. This
-- controls the change of every cumulative charge, even inside the transition.
theorem removed_mass (h : State Z (m+1) t F) (hw : 0 < w)
    (ht : (∫ y, retained F b w y) = t^18) (u : ℝ) :
    massAt F u - cumulative (fromDensity (retained F b w)) u ∈
      Set.Icc (0:ℝ) (((m+1:ℕ):ℝ)-t^18) := by
  let s := {y : Space | ‖y‖ ≤ u}
  have hs : MeasurableSet s := measurableSet_le measurable_norm measurable_const
  have hi := graphDensity_integrable F
  have hj := (retained_valid F b hw).int
  have htotal : (∫ y, graphDensity F y) = ((m+1:ℕ):ℝ) := by
    have hg := graphDensity_integral F (w := fun _ => 1) measurable_const
      (C := 1) (fun _ => by simp)
    simpa only [mul_one,integral_const,smul_eq_mul,marginal_mass,h.mass] using hg
  rw [massAt_eq,← graphDensity_marginal F,cumulative_indicator,cumulative_indicator,
    fromDensity_integral hi (graphDensity_nonneg F),fromDensity_integral hj (retained_nonneg F b w)]
  have hind (f : Space → ℝ) :
      (fun y => f y * (if ‖y‖ ≤ u then (1:ℝ) else 0)) = s.indicator f := by
    funext y
    by_cases hy : ‖y‖ ≤ u <;> simp [s,hy]
  rw [hind,hind,← integral_sub (hi.indicator hs) (hj.indicator hs),← htotal,← ht,
    ← integral_sub hi hj]
  refine ⟨integral_nonneg fun y => ?_,integral_mono
    ((hi.indicator hs).sub (hj.indicator hs)) (hi.sub hj) fun y => ?_⟩
  · by_cases hy : y ∈ s <;> simp [hy,retained_le F b w y]
  · by_cases hy : y ∈ s <;> simp [hy,retained_le F b w y]

theorem layer_loss (h : State Z (m+1) t F) (ha : 0 < a)
    (hc : massAt F a = t^18) (hw : 0 < w) (hs : w ≤ a/2)
    (hb : b ∈ Set.Icc (a-w) a) (ht : (∫ y, retained F b w y) = t^18) (u : ℝ) :
    (massAt F (5*a)-t^18)^2 * tailLayer (5*a) u -
      2*t^18*(((m+1:ℕ):ℝ)-t^18) * (tailLayer b u - tailLayer (b+w) u) ≤
      layerDifference (t^18) (marginal F) (fromDensity (retained F b w)) u := by
  have hv := retained_valid F b hw
  rw [layerDifference,← massAt_eq]
  rcases lt_or_ge u b with hl|hl
  · rw [hv.inner F u (fun _ hy => retained_inner F hw (hy.trans hl.le))]
    simp [tailLayer,hl.not_ge,show ¬ 5*a ≤ u by linarith only [hl,hb.2,ha],
      show ¬ b+w ≤ u by linarith only [hl,hw]]
  rcases lt_or_ge u (b+w) with hu|hu
  · have h5 : ¬ 5*a ≤ u := by linarith only [hu,hb.2,hs,ha]
    have hm := removed_mass h hw ht u
    have hm0 := massAt_nonneg F u
    have hn : 0 ≤ cumulative (fromDensity (retained F b w)) u := integral_nonneg fun _ => zero_le_one
    have hh := mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 2*t^18)
    have hloss := mul_nonneg hm.1 (add_nonneg hm0 hn)
    simp only [tailLayer,ite_eq_right h5,ite_eq_left hl,ite_eq_right hu.not_ge,zero_div,
      mul_zero,sub_zero,zero_sub,mul_one_div,← neg_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [hh,hloss]
  rw [hv.outer u (fun _ hy => retained_outer F hw (hu.trans hy.le)),ht]
  simp only [tailLayer,ite_eq_left hl,ite_eq_left hu,sub_self,mul_zero,sub_zero,
    zero_pow (by decide : 2 ≠ 0)]
  split
  next hu' =>
    rw [mul_one_div,sub_sq_comm (t^18)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hc ▸ mass_mono F (show a ≤ 5*a by linarith)))
      (sub_le_sub_right (mass_mono F hu') _) 2
  · rw [zero_div,mul_zero]; positivity

theorem transition_cost (ha : 0 < a) (hw : 0 < w) (hs : w ≤ a/2)
    (hb : b ∈ Set.Icc (a-w) a) {c : ℝ} (hc : 0 ≤ c) :
    c * (1/b - 1/(b+w))/2 ≤ c*w/a^2 := by
  have h₁ : a/2 ≤ b := by linarith only [hb.1,hs]
  have h₂ : a ≤ b+w := by linarith only [hb.1]
  have hp : 0 < b := by linarith only [ha,h₁]
  have hm := mul_le_mul h₁ h₂ ha.le hp.le
  rw [show 1/b - 1/(b+w) = w/(b*(b+w)) by field_simp; ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hw.le (by positivity) hm) hc)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem near_estimate (h : State Z (m+1) t F) (ha : 0 < a)
    (hc : massAt F a = t^18) (hw : 0 < w) (hs : w ≤ a/2) :
    (massAt F (5*a)-t^18)^2/(10*a) ≤ K t + π^2*((m+1:ℕ):ℝ)/(8*w^2) +
      2*t^18*(((m+1:ℕ):ℝ)-t^18)*w/a^2 := by
  obtain ⟨b,hb,htr⟩ := tune F a hw
  have ht := htr.trans hc
  have hr := retained_valid F b hw
  have := fromDensity_finite hr.int hr.pos
  have hp : 0 < b := by linarith only [ha,hs,hb.1]
  have hp' : 0 < b+w := by positivity
  have h5 : 0 < 5*a := by positivity
  have hq : t^18 ≤ ((m+1:ℕ):ℝ) := by rw [h.charge]; exact_mod_cast h.excess.le
  let C := 2*t^18*(((m+1:ℕ):ℝ)-t^18)
  let G := (massAt F (5*a)-t^18)^2
  obtain ⟨hl,hv⟩ := layer_cake_difference (ν := fromDensity (retained F b w)) (t^18)
    (marginal_ac F) (marginal_attraction F).1 (withDensity_absolutelyContinuous _ _) hr.attraction
  have hj : IntegrableOn (fun u => tailLayer b u - tailLayer (b+w) u) (Set.Ioi 0) :=
    (tail_int hp).integrable.sub (tail_int hp').integrable
  have hi := (tail_int h5).integrable.const_mul G
  have hd := integral_mono (hi.sub (hj.integrable.const_mul C)) hl (layer_loss h ha hc hw hs hb ht)
  simp only [Pi.sub_apply] at hd
  rw [integral_sub hi (hj.integrable.const_mul C),integral_const_mul,integral_const_mul,
    integral_sub (tail_int hp).integrable (tail_int hp').integrable,tail_integral hp,
    tail_integral hp',tail_integral h5] at hd
  have hh := h.trial (graph_radial_hartree Z F h.mass (chi_lip b hw) (chi_range b w))
  have hk := kinetic_bound F h.mass b hw
  have hc0 : 0 ≤ C := mul_nonneg (by positivity) (sub_nonneg.mpr hq)
  have hm := transition_cost ha hw hs hb hc0
  change radialV _ _ ≤ radialV _ (fromDensity (retained F b w)) + _ - _ + _ at hh
  rw [← h.charge] at hh
  change G/(10*a) ≤ K t + _ + C*w/a^2
  rw [show G/(10*a) = G*(1/(5*a))/2 by ring]
  linarith only [hd,hv,hh,hk,hm]

end
end AtomicIonization.Unconditional.Screening.Refined
