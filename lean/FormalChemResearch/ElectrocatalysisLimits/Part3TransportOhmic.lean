/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: uncompensated ohmic-drop curvature identity and rule M7.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportSigned
public import FormalChem.Electrochemistry.OverpotentialDecomposition

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations

noncomputable section

/-! ## Ohmic drop (measured potential) -/

/-- Measured potential `E = η + R_u j(η)` as a function of true overpotential. -/
def ohmicPotential (Ru : ℝ) (j : ℝ → ℝ) : ℝ → ℝ := fun t => t + Ru * j t

/-- Second-derivative identity for the logarithm of the current as a function of
measured potential `E = η + R_u j(η)`. -/
theorem ohmic_curvature_identity
    {Ru η g g' : ℝ} {j M : ℝ → ℝ}
    (_hRu : 0 ≤ Ru)
    (hjpos : 0 < j η)
    (hj_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t)
    (hlog : deriv (fun t => Real.log (j t)) η = g)
    (hlog2 : deriv (fun t => deriv (fun s => Real.log (j s)) t) η = g')
    (hE2 : HasDerivAt (deriv (ohmicPotential Ru j))
        (Ru * j η * (g' + g ^ 2)) η)
    (hM_loc : ∀ᶠ e in 𝓝 (η + Ru * j η), DifferentiableAt ℝ M e)
    (hM2_diff : DifferentiableAt ℝ (deriv M) (η + Ru * j η))
    (hME : ∀ t, M (t + Ru * j t) = Real.log (j t))
    (hQ : 0 < 1 + Ru * j η * g) :
    deriv (fun e => deriv M e) (η + Ru * j η)
      = (g' - Ru * j η * g ^ 3) / (1 + Ru * j η * g) ^ 3 := by
  let E : ℝ → ℝ := ohmicPotential Ru j
  let e0 : ℝ := η + Ru * j η
  let Q : ℝ := 1 + Ru * j η * g
  let E2 : ℝ := Ru * j η * (g' + g ^ 2)
  let L : ℝ → ℝ := fun t => Real.log (j t)
  let MC : ℝ → ℝ := fun t => M (E t)
  have hj_eta : DifferentiableAt ℝ j η := hj_loc.self_of_nhds
  have hlogj : HasDerivAt L (deriv j η / j η) η :=
    hj_eta.hasDerivAt.log hjpos.ne'
  have hgval : g = deriv j η / j η := by
    rw [← hlog]
    exact hlogj.deriv
  have hjderiv : deriv j η = j η * g := by
    rw [hgval]
    field_simp [hjpos.ne']
  have hE_has : HasDerivAt E Q η := by
    have h0 := (hasDerivAt_id η).add (hj_eta.hasDerivAt.const_mul Ru)
    have hfun : id + (fun t : ℝ => Ru * j t) = fun t : ℝ => t + Ru * j t := by
      funext t; rfl
    rw [hfun] at h0
    have hval : (1 : ℝ) + Ru * deriv j η = Q := by
      dsimp [Q]; rw [hjderiv]; ring
    rw [hval] at h0
    exact h0
  have hE_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ E t := by
    filter_upwards [hj_loc] with t ht
    dsimp [E, ohmicPotential]
    exact differentiableAt_id.add (ht.const_mul Ru)
  have hM_comp : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ M (E t) :=
    hE_has.continuousAt.eventually_mem hM_loc
  have hcomp_deriv : (fun t => deriv MC t)
      =ᶠ[𝓝 η] fun t => deriv M (E t) * deriv E t := by
    filter_upwards [hM_comp, hE_loc] with t htM htE
    have h := deriv_comp (h₂ := M) (h := E) (x := t) htM htE
    dsimp [MC, E]
    simpa [Function.comp_def] using h
  have hMC_g : deriv MC η = g := by
    have hEq : MC = L := by
      funext t
      dsimp [MC, L, E, ohmicPotential]
      exact hME t
    rw [hEq]
    exact hlog
  have hMC_g' : deriv (deriv MC) η = g' := by
    have hEq : MC = L := by
      funext t
      dsimp [MC, L, E, ohmicPotential]
      exact hME t
    rw [hEq]
    exact hlog2
  have hMC_deriv_eq : deriv MC η = deriv M e0 * Q := by
    have h1 := hcomp_deriv.self_of_nhds
    dsimp only at h1
    rw [hE_has.deriv] at h1
    simpa [e0, E, ohmicPotential] using h1
  have hm_val : deriv M e0 * Q = g := by
    rw [← hMC_deriv_eq, hMC_g]
  have hE_deriv_has : HasDerivAt (deriv E) E2 η := by
    simpa [E, E2, Q] using hE2
  have hderivM_has : HasDerivAt (deriv M) (deriv (deriv M) e0) e0 :=
    hM2_diff.hasDerivAt
  have hderivM_comp : HasDerivAt (fun t => deriv M (E t))
      (deriv (deriv M) e0 * Q) η := by
    have h := hderivM_has.comp η hE_has
    have hfun : (deriv M ∘ E) = fun t => deriv M (E t) := by rfl
    rw [hfun] at h
    change HasDerivAt (fun t => deriv M (E t)) (deriv (deriv M) (E η) * Q) η at h
    simpa [e0, E, ohmicPotential] using h
  have hHfun_has : HasDerivAt (fun t => deriv M (E t) * deriv E t)
      (deriv (deriv M) e0 * Q * Q + deriv M e0 * E2) η := by
    have h := hderivM_comp.mul hE_deriv_has
    have hfun : ((fun t => deriv M (E t)) * deriv E)
        = fun t => deriv M (E t) * deriv E t := by
      funext t; rfl
    rw [hfun, hE_has.deriv] at h
    simpa [e0, E, ohmicPotential] using h
  have hHfun_deriv : deriv (fun t => deriv M (E t) * deriv E t) η
      = deriv (deriv M) e0 * Q * Q + deriv M e0 * E2 := hHfun_has.deriv
  have hsecond_eq : deriv (deriv MC) η
      = deriv (deriv M) e0 * Q * Q + deriv M e0 * E2 := by
    have h1 : deriv (deriv MC) η
        = deriv (fun t => deriv M (E t) * deriv E t) η := hcomp_deriv.deriv_eq
    rw [h1, hHfun_deriv]
  have hmain : g' = deriv (deriv M) e0 * Q ^ 2 + deriv M e0 * E2 := by
    rw [← hMC_g', hsecond_eq]
    ring
  have hMval : deriv M e0 = g / Q := by
    rw [eq_div_iff hQ.ne']
    exact hm_val
  have hQ3 : deriv (deriv M) e0 * Q ^ 3 = g' - Ru * j η * g ^ 3 := by
    have h1 : g' * Q = deriv (deriv M) e0 * Q ^ 3 + deriv M e0 * E2 * Q := by
      calc g' * Q = (deriv (deriv M) e0 * Q ^ 2 + deriv M e0 * E2) * Q := by
            rw [← hmain]
        _ = deriv (deriv M) e0 * Q ^ 3 + deriv M e0 * E2 * Q := by ring
    have h2 : deriv M e0 * E2 * Q = (deriv M e0 * Q) * E2 := by ring
    rw [h2, hm_val] at h1
    dsimp [Q, E2] at h1 ⊢
    have h3 : g' * (1 + Ru * j η * g)
        = g' - Ru * j η * g ^ 3
          + (g * (Ru * j η * (g' + g ^ 2))) := by ring
    rw [h3] at h1
    linarith
  rw [eq_div_iff (pow_ne_zero 3 hQ.ne')]
  exact hQ3

/-- Ohmic-drop curvature is nonpositive under `g' ≤ 0`, `R_u ≥ 0`, `g ≥ 0`. -/
theorem ohmic_curvature_nonpos
    {Ru η g g' : ℝ} {j M : ℝ → ℝ}
    (hRu : 0 ≤ Ru)
    (hjpos : 0 < j η)
    (hg_nonneg : 0 ≤ g)
    (hQ : 0 < 1 + Ru * j η * g)
    (hg'_nonpos : g' ≤ 0)
    (hj_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t)
    (hlog : deriv (fun t => Real.log (j t)) η = g)
    (hlog2 : deriv (fun t => deriv (fun s => Real.log (j s)) t) η = g')
    (hE2 : HasDerivAt (deriv (ohmicPotential Ru j))
        (Ru * j η * (g' + g ^ 2)) η)
    (hM_loc : ∀ᶠ e in 𝓝 (η + Ru * j η), DifferentiableAt ℝ M e)
    (hM2_diff : DifferentiableAt ℝ (deriv M) (η + Ru * j η))
    (hME : ∀ t, M (t + Ru * j t) = Real.log (j t)) :
    deriv (fun e => deriv M e) (η + Ru * j η) ≤ 0 := by
  rw [ohmic_curvature_identity hRu hjpos hj_loc hlog hlog2 hE2 hM_loc hM2_diff hME hQ]
  apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hQ.le 3)
  have hnum : g' - Ru * j η * g ^ 3 ≤ 0 := by
    have hg3 : 0 ≤ g ^ 3 := by positivity
    have hprod : 0 ≤ Ru * j η * g ^ 3 := mul_nonneg (mul_nonneg hRu hjpos.le) hg3
    linarith
  exact hnum

/-- Contrapositive: measured positive curvature with `1 + R_u j g > 0` forces
positive kinetic curvature `g' > 0`. -/
theorem ohmic_positive_curvature_implies_kinetic_positive
    {Ru η g g' : ℝ} {j M : ℝ → ℝ}
    (hRu : 0 ≤ Ru)
    (hjpos : 0 < j η)
    (hg_nonneg : 0 ≤ g)
    (hQ : 0 < 1 + Ru * j η * g)
    (hpos : 0 < deriv (fun e => deriv M e) (η + Ru * j η))
    (hj_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t)
    (hlog : deriv (fun t => Real.log (j t)) η = g)
    (hlog2 : deriv (fun t => deriv (fun s => Real.log (j s)) t) η = g')
    (hE2 : HasDerivAt (deriv (ohmicPotential Ru j))
        (Ru * j η * (g' + g ^ 2)) η)
    (hM_loc : ∀ᶠ e in 𝓝 (η + Ru * j η), DifferentiableAt ℝ M e)
    (hM2_diff : DifferentiableAt ℝ (deriv M) (η + Ru * j η))
    (hME : ∀ t, M (t + Ru * j t) = Real.log (j t)) :
    0 < g' := by
  have hid := ohmic_curvature_identity hRu hjpos hj_loc hlog hlog2 hE2
    hM_loc hM2_diff hME hQ
  rw [hid] at hpos
  have hQpos : 0 < (1 + Ru * j η * g) ^ 3 := pow_pos hQ 3
  have hnum_pos : 0 < g' - Ru * j η * g ^ 3 := by
    have h := (div_pos_iff_of_pos_right hQpos).mp hpos
    exact h
  have hg3 : 0 ≤ g ^ 3 := by positivity
  have hprod : 0 ≤ Ru * j η * g ^ 3 := mul_nonneg (mul_nonneg hRu hjpos.le) hg3
  linarith

/-! ## Bridge to native `FormalChem.Electrochemistry.OverpotentialDecomposition` -/

/-- An affine ohmic potential drop is a native upstream `OhmicPotentialProfile`. -/
theorem ohmicPotentialProfile_affine (i κ L φ0 : ℝ) (_hκ : 0 < κ) :
    FormalChem.Electrochemistry.OverpotentialDecomposition.OhmicPotentialProfile i κ L
      (fun x => φ0 - i / κ * x) := by
  refine ⟨by fun_prop, fun x _ => ?_⟩
  have h : HasDerivAt (fun y : ℝ => φ0 - i / κ * y) (0 - i / κ * 1) x :=
    (hasDerivAt_const x φ0).sub ((hasDerivAt_id x).const_mul (i / κ))
  simpa [neg_div] using h

/-- The native limiting diffusion flux is positive for positive data. -/
theorem limitingFlux_pos {D δ bulk : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) :
    0 < FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ := by
  unfold FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux
  positivity

/-- The surface concentration of a native `SteadyDiffusionLayer` is linear in
`flux / limitingFlux`. -/
theorem diffusionLayer_surface_eq_limiting {D δ bulk flux : ℝ} {c : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk)
    (h : FormalChem.Electrochemistry.OverpotentialDecomposition.SteadyDiffusionLayer
      D δ bulk flux c) :
    c 0 = bulk * (1 - flux /
      FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ) :=
  FormalChem.Electrochemistry.OverpotentialDecomposition.diffusionLayer_surface_eq
    hD hδ hb h

/-- The surface concentration vanishes exactly at the native limiting flux. -/
theorem surface_eq_zero_at_limitingFlux {D δ bulk : ℝ} {c : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk)
    (h : FormalChem.Electrochemistry.OverpotentialDecomposition.SteadyDiffusionLayer
      D δ bulk (FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ) c) :
    c 0 = 0 := by
  rw [diffusionLayer_surface_eq_limiting hD hδ hb h]
  have hne : FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ ≠ 0 :=
    (limitingFlux_pos hD hδ hb).ne'
  field_simp [hne]
  ring

/-- Full voltage decomposition with a native `Kinetics`, diffusion layer and
ohmic profile (`OverpotentialDecomposition.voltage_decomposition_of_transport`). -/
theorem voltage_decomposition_of_transport_bridge
    (K : FormalChem.Electrochemistry.OverpotentialDecomposition.Kinetics)
    {D δ bulk flux i κ L metal standard scale : ℝ} {c φ : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (hκ : 0 < κ) (hL : 0 < L)
    (hd : FormalChem.Electrochemistry.OverpotentialDecomposition.SteadyDiffusionLayer
      D δ bulk flux c)
    (hf : flux < FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ)
    (ho : FormalChem.Electrochemistry.OverpotentialDecomposition.OhmicPotentialProfile i κ L φ)
    (hkin : Chemlib.Electrochemistry.bvCurrent K.i0 K.alpha K.f
      (metal - φ 0 -
        FormalChem.Electrochemistry.OverpotentialDecomposition.equilibrium
          standard scale (c 0)) = i) :
    metal - φ L =
      FormalChem.Electrochemistry.OverpotentialDecomposition.equilibrium standard scale bulk +
      FormalChem.Electrochemistry.OverpotentialDecomposition.activation K i +
      scale * Real.log (1 - flux /
        FormalChem.Electrochemistry.OverpotentialDecomposition.limitingFlux D bulk δ) +
      i * (L / κ) :=
  FormalChem.Electrochemistry.OverpotentialDecomposition.voltage_decomposition_of_transport
    K hD hδ hb hκ hL hd hf ho hkin

/-- Activation, concentration and ohmic losses are nonnegative
(`OverpotentialDecomposition.driven_losses_nonneg`). -/
theorem driven_losses_nonneg_bridge
    (K : FormalChem.Electrochemistry.OverpotentialDecomposition.Kinetics)
    {i scale surface bulk R : ℝ}
    (hi : 0 ≤ i) (hb : 0 < bulk) (hs : bulk ≤ surface) (hscale : 0 ≤ scale) (hR : 0 ≤ R) :
    0 ≤ FormalChem.Electrochemistry.OverpotentialDecomposition.activation K i ∧
      0 ≤ scale * Real.log (surface / bulk) ∧ 0 ≤ i * R :=
  FormalChem.Electrochemistry.OverpotentialDecomposition.driven_losses_nonneg
    K hi hb hs hscale hR

/-- At high current the native activation overpotential is eventually dominated by
any positive ohmic drop (`OverpotentialDecomposition.high_current_ohmic_dominates`). -/
theorem high_current_ohmic_dominates_bridge
    (K : FormalChem.Electrochemistry.OverpotentialDecomposition.Kinetics)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in Filter.atTop,
      FormalChem.Electrochemistry.OverpotentialDecomposition.activation K i < i * R :=
  FormalChem.Electrochemistry.OverpotentialDecomposition.high_current_ohmic_dominates K hR


end

end FormalChemResearch.ElectrocatalysisLimits
