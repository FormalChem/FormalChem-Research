module

public import FormalChemResearch.UniversalIonization.Neutrality.ThomasFermi

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Coherent
open MeasureTheory Universal OAI.CoulombAtom RealHamiltonian SublinearCoulomb Slater Filter
open scoped Real Topology
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] E

-- The variational comparison uses exactly Stage 7's limiting trial
-- theorem. Domination supplies the trace constraint and the direct term.
theorem trial_comparison {Z : ℕ} {ρ σ : Position → ℝ} {T : ℝ}
    (ha : TFAdmissible Z ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hr : radialize (fromDensity ρ) = fromDensity ρ)
    (hs : RadialIMS.TrialDensity σ) (hle : σ ≤ᵐ[volume] ρ)
    {κ : ℕ → Type} [∀ k, Fintype (κ k)] (u : ∀ k, Fin 2 → κ k → Orbital)
    (hu : ∀ k s i, Regular (u k s i)) (hc : ∀ k s, Contractive (u k s))
    (hb : ∀ k, frameDensity (u k) ≤ᵐ[volume] σ)
    (hd : ∀ᵐ y, Tendsto (fun k => frameDensity (u k) y) atTop (𝓝 (σ y)))
    (ht : Tendsto (fun k => frameT (u k)) atTop (𝓝 T)) :
    E Z Z ≤ tfFunctional Z ρ + (attractionTF Z ρ - attractionTF Z σ) + (T-kineticTF ρ) := by
  have hm := (integral_mono_ae hs.int ha.2.1 hle).trans_eq ha.2.2.1
  have he := radial_hartree Z Z u hu hc hs.int hs.pos hs.nuc hm hb hd ht
  have hdir := radial_direct_mono hs.int ha.2.1 hs.pos hp hle ha.2.2.2.2.1
  rw [hr] at hdir
  rw [radialV,Screening.attraction,fromDensity_integral hs.int hs.pos] at he
  simp only [mul_one_div] at he
  rw [direct_identity ha hp]
  unfold attractionTF directTF
  linarith only [he,hdir]

theorem radial_comparison {Z : ℕ} {ρ σ : Position → ℝ} {T e inner outer : ℝ}
    (ha : TFAdmissible Z ρ) (hr : radialize (fromDensity ρ) = fromDensity ρ)
    (he : ∀ y, ρ y = tfDensity * phi Z ρ y * √(phi Z ρ y))
    (hv : 2 * kineticTF ρ = attractionTF Z ρ - directTF ρ)
    (hs : RadialIMS.TrialDensity σ) (hle : σ ≤ᵐ[volume] ρ)
    {κ : ℕ → Type} [∀ k, Fintype (κ k)] (u : ∀ k, Fin 2 → κ k → Orbital)
    (hu : ∀ k s i, Regular (u k s i)) (hc : ∀ k s, Contractive (u k s))
    (hb : ∀ k, frameDensity (u k) ≤ᵐ[volume] σ)
    (hd : ∀ᵐ y, Tendsto (fun k => frameDensity (u k) y) atTop (𝓝 (σ y)))
    (ht : Tendsto (fun k => frameT (u k)) atTop (𝓝 T))
    (hnuclear : attractionTF Z ρ - attractionTF Z σ ≤
      8/(3*Real.pi) * headMass (4*B) * (Z:ℝ)^2)
    (hkinetic : T-kineticTF ρ ≤ gradientIntegral * (Z:ℝ)^2)
    (hims : -e ≤ inner + outer)
    (hclr : inner ≤ (2*(116/1000)*(2*√2)) * (2/5) * (4*Real.pi) *
      headMass (2*B) * (1+h₂/B)^2 * √(1+h₂/B) * (Z:ℝ)^2)
    (hweyl : ExteriorTrace Z (phaseIntegral Z ρ) outer) :
    Nonempty (RadialComparison Z (E Z Z) e (directTF ρ)) :=
  ⟨⟨kineticTF ρ,attractionTF Z ρ,∫ y, ρ y * phi Z ρ y,tfFunctional Z ρ,phaseIntegral Z ρ,
    tf_virial ha hr he hv,attractionTF Z ρ - attractionTF Z σ,T-kineticTF ρ,inner,outer,
    trial_comparison ha (density_cap he).1 hr hs hle u hu hc hb hd ht,
    hnuclear,hkinetic,hims,hclr,hweyl⟩⟩


-- End-to-end use of the original Stage 8 reduction, separate from
-- the unconditional direct estimate. All trial and spectral inputs
-- below refer to the same charge, density and signed lower bound.
theorem critical_via_tf (ρ : ℕ → Position → ℝ) (e : ℕ → ℝ)
    (had : ∀ Z : ℕ, TFAdmissible Z (ρ Z))
    (hr : ∀ Z, radialize (fromDensity (ρ Z)) = fromDensity (ρ Z))
    (he : ∀ Z y, ρ Z y = tfDensity * phi Z (ρ Z) y * √(phi Z (ρ Z) y))
    (tail : ∀ Z : ℕ, 1 ≤ Z → ∀ u : ℝ, 0 < u →
      Z - 4*Adaptive.sommerfeld/u^3 ≤ cumulative (fromDensity (ρ Z)) u)
    (fieldCost : ∀ u : ℝ, 0 < u → ∀ x : Position, 4*u < ‖x‖ →
      (∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤ 32/3*Real.pi*u)
    (trace : ∀ Z : ℕ, 1 ≤ Z → Adaptive.FrameLower Z (fromDensity (ρ Z)) (e Z))
    (hv : ∀ Z : ℕ, 1 ≤ Z → 2*kineticTF (ρ Z) = attractionTF Z (ρ Z) - directTF (ρ Z))
    (trials : ∀ Z : ℕ, 1 ≤ Z →
      ∃ (σ : Position → ℝ) (T : ℝ) (κ : ℕ → Type) (_ : ∀ k, Fintype (κ k))
        (u : ∀ k, Fin 2 → κ k → Orbital),
        RadialIMS.TrialDensity σ ∧ σ ≤ᵐ[volume] ρ Z ∧
        (∀ k s i, Regular (u k s i)) ∧ (∀ k s, Contractive (u k s)) ∧
        (∀ k, frameDensity (u k) ≤ᵐ[volume] σ) ∧
        (∀ᵐ y, Tendsto (fun k => frameDensity (u k) y) atTop (𝓝 (σ y))) ∧
        Tendsto (fun k => frameT (u k)) atTop (𝓝 T) ∧
        attractionTF Z (ρ Z) - attractionTF Z σ ≤ 8/(3*Real.pi)*headMass (4*B)*(Z:ℝ)^2 ∧
        T-kineticTF (ρ Z) ≤ gradientIntegral*(Z:ℝ)^2)
    (split : ∀ Z : ℕ, 1 ≤ Z → ∃ inner outer : ℝ, -(e Z) ≤ inner + outer ∧
      inner ≤ (2*(116/1000)*(2*√2)) * (2/5) * (4*Real.pi) *
        headMass (2*B) * (1+h₂/B)^2 * √(1+h₂/B) * (Z:ℝ)^2 ∧
      Nonempty (ExteriorTrace Z (phaseIntegral Z (ρ Z)) outer))
    (Z : ℕ) (hz : 1 ≤ Z) :
    (criticalNumber E Z : ℝ) ≤ Z + (16077/100)*(Z:ℝ)^((6:ℝ)/7) := by
  refine critical_67 (tf_screening ρ e had hr he tail fieldCost trace) ?_ Z hz
  intro n hn
  obtain ⟨σ,T,κ,inst,u,hs,hle,hu,hc,hb,hd,ht,hnu,hki⟩ := trials n hn
  obtain ⟨inner,outer,hims,hclr,⟨hw⟩⟩ := split n hn
  exact radial_comparison (had n) (hr n) (he n) (hv n hn) hs hle u hu hc hb hd ht hnu hki
    hims hclr hw

end
end AtomicIonization.Unconditional.Screening.Coherent
