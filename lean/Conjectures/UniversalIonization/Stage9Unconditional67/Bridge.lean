import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearRadialIMS
import Conjectures.UniversalIonization.Stage8Sublinear67.AdaptiveShell67
import Conjectures.UniversalIonization.Stage9Unconditional67.Configuration
import Conjectures.UniversalIonization.Stage9Unconditional67.Field
import Conjectures.UniversalIonization.Stage9Unconditional67.Trace

namespace W4Ionization.Unconditional.Screening.Adaptive
open MeasureTheory Universal OAI.CoulombAtom RealHamiltonian SublinearCoulomb Rotation
open private count_memLp count_nonneg
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearExtBound
open scoped Real
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

theorem radial_screen {ν : Measure Position} [IsFiniteMeasure ν] (ha : ν ≪ volume)
    (hr : radialize ν = ν) {u : ℝ} (hu : 0 < u) {x : Position} (hx : 4*u < ‖x‖) :
    cumulative ν u ≤ ∫ y, screen u x y ∂ν := by
  have hl := screen_lipschitz hu hx.le
  have hi := hl.continuous.integrable_of_hasCompactSupport
    (μ := radialize ν) (screen_compact hu x)
  rw [radialize,integrable_map_measure hl.continuous.aestronglyMeasurable
    measurable_rotate.aemeasurable] at hi
  change Integrable (fun p => screen u x (rotate p)) (ν.prod law) at hi
  conv => rhs; rw [← hr]
  rw [cumulative_indicator,radialize,integral_map measurable_rotate.aemeasurable
    hl.continuous.aestronglyMeasurable,integral_prod _ hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by dsimp; split <;> norm_num)
    hi.integral_prod_left ?_
  filter_upwards [ha.ae_le (volume.ae_ne 0)] with y hy
  by_cases h : ‖y‖ ≤ u
  · have h₁ (g : Rotation.G) : screen u x (rotate (y,g)) = ‖x‖ * (1/‖Rotation.act g y - x‖) := by
      rw [screen,innerCut_one hu (by simpa [rotate,Rotation.norm_act] using h),one_mul,mul_one_div]
      rfl
    simp_rw [ite_eq_left h,h₁]
    rw [integral_const_mul,shell_average x hy,max_eq_left (by linarith),mul_one_div,
      div_self (by linarith)]
  rw [ite_eq_right h]
  exact integral_nonneg fun _ => mul_nonneg (innerCut_range _ _).1
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

-- This separate, conditional route constructs the original Stage 8
-- record. None of its extra premises occur in the direct proof in Main.
theorem screening_input (ν : ℕ → Measure Position) [∀ Z, IsFiniteMeasure (ν Z)]
    (e : ℕ → ℝ)
    (density : ∀ Z : ℕ, 1 ≤ Z → ∃ ρ : Position → ℝ, RadialIMS.TrialDensity ρ ∧
      ν Z = fromDensity ρ ∧
      ∀ᵐ y ∂volume, ρ y ≤ Coherent.tfDensity * (Z/‖y‖) * √(Z/‖y‖))
    (neutral : ∀ Z : ℕ, 1 ≤ Z → (ν Z).real Set.univ = Z)
    (radial : ∀ Z : ℕ, 1 ≤ Z → radialize (ν Z) = ν Z)
    (tail : ∀ Z : ℕ, 1 ≤ Z → ∀ u : ℝ, 0 < u → Z - 4*sommerfeld/u^3 ≤ cumulative (ν Z) u)
    (fieldCost : ∀ u : ℝ, 0 < u → ∀ x : Position, 4*u < ‖x‖ →
      (∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤ 32/3*Real.pi*u)
    (trace : ∀ Z : ℕ, 1 ≤ Z → FrameLower Z (ν Z) (e Z)) :
    ScreeningInput Configuration E HasEigenLeThreshold e (fun Z => cross (ν Z) (ν Z)/2) where
  particleCap := particleCap
  threshold := energy_eq_threshold_of_not_hasEigen
  ground := by
    intro Z N hz hn he
    have hz' : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
    have hn' : 1 ≤ N := by omega
    obtain ⟨F,_,hw,ht,hg,hm,_,ha⟩ := ground hz hn' he
    obtain ⟨ρ,hρ,heq,hcap⟩ := density Z hz
    have hac : ν Z ≪ volume := by rw [heq]; exact withDensity_absolutelyContinuous _ _
    have hi : Integrable (fun y => 1/‖y‖) (ν Z) := by rw [heq]; exact hρ.attraction
    have hb := radial_bound hac hi
    rw [radial Z hz] at hb
    obtain ⟨c,hc⟩ := configuration hz hn.le hm hg ha hb hρ.int hρ.pos heq hcap
      (trace_on_graph hb (trace Z hz) hn' hm)
    refine ⟨configLaw F,config_probability hm,c,?_⟩
    intro u hu
    rw [hc]
    obtain ⟨hi',hrem⟩ := removal hn' hw ht hm hu
    refine ⟨exteriorCount u,exteriorPairs u,ae_of_all _ (count_nonneg u),
      count_memLp F hu,hi',hrem,?_,?_⟩
    · filter_upwards [config_ae F] with X hX
      exact screening hz' hu hb (fieldCost u hu)
        (fun _ hx => (tail Z hz u hu).trans (radial_screen hac (radial Z hz) hu hx)) hX.1 hX.2
    · filter_upwards [config_ae F] with X hX
      exact exterior_mass hz' hb (neutral Z hz) hu hX.1

end
end W4Ionization.Unconditional.Screening.Adaptive
