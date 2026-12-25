module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialIMS

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Filter Slater Universal RealHamiltonian SublinearCoulomb RadialIMS
open scoped Real
noncomputable section
set_option maxHeartbeats 600000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

variable {Z N m : ℕ} {t b c a w : ℝ} {F : fermionGraph N}

namespace RadialIMS

def tailLayer (a u : ℝ) := (if a ≤ u then (1:ℝ) else 0) / u^2

theorem tail_integral (ha : 0 < a) :
    (∫ u in Set.Ioi (0:ℝ), tailLayer a u) = 1/a := reciprocal_layer ha

theorem tail_int (ha : 0 < a) : IntegrableOn (tailLayer a) (Set.Ioi 0) :=
  nonzeroIntegrable ((one_div_pos.mpr ha).trans_eq (tail_integral ha).symm)

/-- Below the cutoff the two layers cancel. Beyond it the trial deficit can
only decrease, and vanishes once the entire trial mass is inside the ball. -/
private theorem compare_point {ν : Measure Position} [IsFiniteMeasure ν]
    {z : ℝ} (hbc : b ≤ c) (hin : ∀ u, u ≤ b → cumulative ν u = massAt F u)
    (hout : ∀ u, c ≤ u → cumulative ν u = z)
    {g : ℝ → ℝ} (hzero : ∀ u, u < b → g u = 0)
    (hg : ∀ u, b ≤ u → g u ≤ (z - massAt F u)^2 / u^2) (u : ℝ) :
    g u - (z - massAt F b)^2 * (tailLayer b u - tailLayer c u) ≤
      layerDifference z (marginal F) ν u := by
  rw [layerDifference,← massAt_eq]
  rcases lt_or_ge u b with h|h
  · simp [hin u h.le,hzero u h,tailLayer,h.not_ge,(h.trans_le hbc).not_ge]
  rcases lt_or_ge u c with hc|hc
  · have hl := cumulative_mono ν h
    rw [hin b le_rfl] at hl
    have hu := cumulative_mono ν hc.le
    rw [hout c le_rfl] at hu
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left hl z) 2
    rw [tailLayer,tailLayer,ite_eq_left h,ite_eq_right hc.not_ge,zero_div,sub_zero,mul_one_div,sub_div]
    exact sub_le_sub (hg u h) (div_le_div_of_nonneg_right hs (sq_nonneg _))
  simpa only [tailLayer,ite_eq_left h,ite_eq_left hc,sub_self,mul_zero,sub_zero,hout u hc,
    zero_pow (by decide : 2 ≠ 0)] using hg u h

theorem compare_layers {F : fermionGraph (m+1)} (h : State Z (m+1) t F)
    {ρ : Position → ℝ} (hρ : TrialDensity ρ)
    {T : ℝ} (he : E Z (m+1) ≤ T + radialV Z (fromDensity ρ)) (hb : 0 < b) (hbc : b ≤ c)
    (hin : ∀ y, ‖y‖ ≤ b → ρ y = graphDensity F y)
    (hout : ∀ y, c < ‖y‖ → ρ y = 0) (hm : (∫ y, ρ y) = t^18)
    {g : ℝ → ℝ} (hi : IntegrableOn g (Set.Ioi 0)) (hzero : ∀ u, u < b → g u = 0)
    (hg : ∀ u, b ≤ u → g u ≤ (t^18 - massAt F u)^2 / u^2) :
    (∫ u in Set.Ioi (0:ℝ), g u) / 2 ≤
      K t + (T - formKinetic (graphFormVector F)) + (t^18 - massAt F b)^2 * (1/b - 1/c)/2 := by
  have := fromDensity_finite hρ.int hρ.pos
  obtain ⟨hl,hv⟩ := layer_cake_difference (ν := fromDensity ρ) (t^18)
    (marginal_ac F) (marginal_attraction F).1 (withDensity_absolutelyContinuous _ _) hρ.attraction
  have hp := compare_point (F := F) (ν := fromDensity ρ) hbc
    (fun u hu => hρ.inner F u fun y hy => hin y (hy.trans hu))
    (fun u hu => (hρ.outer u fun y hy => hout y (hu.trans_lt hy)).trans hm) hzero hg
  have hc := hb.trans_le hbc
  have hj : IntegrableOn (fun u => tailLayer b u - tailLayer c u) (Set.Ioi 0) :=
    (tail_int hb).integrable.sub (tail_int hc).integrable
  have hd := integral_mono (hi.integrable.sub (hj.integrable.const_mul ((t^18 - massAt F b)^2))) hl hp
  simp only [Pi.sub_apply] at hd
  rw [integral_sub hi.integrable (hj.integrable.const_mul _),integral_const_mul,
    integral_sub (tail_int hb).integrable (tail_int hc).integrable,tail_integral hb,tail_integral hc] at hd
  rw [h.charge] at hv hd ⊢
  linarith only [h.trial he,hv,hd]

theorem tune (F : fermionGraph (m+1)) (a : ℝ) (hw : 0 < w) :
    ∃ b ∈ Set.Icc (a-w) a, (∫ y, retained F b w y) = massAt F a := by
  have lo := (trace_bounds F (a-w) hw).2
  rw [sub_add_cancel] at lo
  exact intermediate_value_Icc (sub_le_self a hw.le) (trace_continuous F hw).continuousOn
    ⟨lo,(trace_bounds F a hw).1⟩

private theorem loss_bound (ha : 0 < a) (hw : 0 < w) (hsmall : w ≤ a/2)
    (hb : b ∈ Set.Icc (a-w) a) {z x : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    (z-x)^2 * (1/b - 1/(b+w))/2 ≤ w*z^2/a^2 := by
  have h₁ : a/2 ≤ b := by linarith only [hb.1,hsmall]
  have h₂ : a ≤ b+w := by linarith only [hb.1]
  have hp : 0 < b := by linarith only [ha,h₁]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hxz) (sub_le_self z hx) 2
  have hm := mul_le_mul h₁ h₂ ha.le hp.le
  rw [show 1/b - 1/(b+w) = w/(b*(b+w)) by field_simp; ring]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ w/(b*(b+w)))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hw.le (by positivity) hm) (sq_nonneg z))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private theorem near_layers {F : fermionGraph (m+1)} (h : State Z (m+1) t F)
    (ha : 0 < a) (hcross : massAt F a = t^18) (hw : 0 < w) (hsmall : w ≤ a/2)
    (hb : b ∈ Set.Icc (a-w) a) (htrace : (∫ y, retained F b w y) = t^18) :
    (massAt F (5*a)-t^18)^2/(10*a) ≤
      K t + π^2 * ((m+1:ℕ):ℝ) / (8*w^2) + w*(t^18)^2/a^2 := by
  have ht := h.positive
  have hA : formNuclear (graphFormVector F) ≤ 4 * (t^18)^((4:ℝ)/3) := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
    exact h.nuclear
  have hlow := crossing_lower F (by positivity) ha hcross hA
  have hbp : 0 < b := by
    have hp : 0 < (t^18)^(-(1:ℝ)/3)/4 := by positivity
    linarith only [hlow,hp,hb.1,hsmall]
  have h5 : 0 < 5*a := by positivity
  let G := (massAt F (5*a) - t^18)^2
  have he := graph_radial_hartree Z F h.mass (chi_lip b hw) (chi_range b w)
  have hi := (tail_int h5).integrable.const_mul G
  have hg (u : ℝ) (_ : b ≤ u) :
      G * tailLayer (5*a) u ≤ (t^18-massAt F u)^2/u^2 := by
    unfold tailLayer
    split
    next hu =>
      rw [mul_one_div,sub_sq_comm (t^18)]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hcross ▸ mass_mono F (show a ≤ 5*a by linarith)))
        (sub_le_sub_right (mass_mono F hu) _) 2
    · rw [zero_div,mul_zero]; positivity
  have hcomp := compare_layers h (retained_valid F b hw) he hbp
    (show b ≤ b+w by linarith) (fun _ => retained_inner F hw)
    (fun _ hy => retained_outer F hw hy.le) htrace hi
    (fun u hu => by simp [tailLayer,show ¬5*a ≤ u by linarith only [hu,hb.2,ha]]) hg
  rw [integral_const_mul,tail_integral h5] at hcomp
  have hl := loss_bound ha hw hsmall hb (massAt_nonneg F b)
    ((mass_mono F hb.2).trans_eq hcross)
  have hk := kinetic_bound F h.mass b hw
  rw [show (massAt F (5*a)-t^18)^2/(10*a) = G * (1/(5*a))/2 by unfold G; ring]
  exact hcomp.trans (add_le_add (add_le_add le_rfl (by linarith only [hk])) hl)

end RadialIMS

theorem State.near (h : State Z N t F) :
    ∀ a, 0 < a → a ≤ 5*radius t → massAt F a = t^18 →
      (massAt F (5*a)-t^18)^2/(10*a) ≤
        K t + (5/2)*t^18/(lam t*a)^2 + lam t*t^36/a := by
  intro a ha _ hcross
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero Z h.excess)
  | succ m =>
    have ht := h.positive
    have hw : 0 < lam t*a := by unfold lam; positivity
    have hsmall : lam t*a ≤ a/2 := by
      have hl : lam t ≤ 1/2 := by
        unfold lam
        apply (div_le_iff₀ (by positivity : 0 < t^4)).mpr
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 180) h.large 2]
      linarith only [mul_le_mul_of_nonneg_right hl ha.le]
    obtain ⟨b,hb,he⟩ := tune F a hw
    have hnear := near_layers h ha hcross hw hsmall hb (he.trans hcross)
    have hn : ((m+1:ℕ):ℝ) ≤ 2*t^18 := by rw [h.charge]; exact_mod_cast h.cap
    have hpi : π^2 ≤ 10 := by nlinarith only [Real.pi_lt_d4,Real.pi_pos]
    refine hnear.trans (add_le_add (add_le_add le_rfl ?_) (le_of_eq ?_))
    · exact (div_le_div_of_nonneg_right (mul_le_mul hpi hn (by positivity) (by norm_num))
        (by positivity : 0 ≤ 8*(lam t*a)^2)).trans_eq (by ring)
    · field_simp

end
end AtomicIonization.Unconditional.Screening
