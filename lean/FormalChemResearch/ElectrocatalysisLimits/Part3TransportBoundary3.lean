module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: coupled boundary-layer curvature identities and the smooth curvature no-go.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportBoundary2

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations

noncomputable section

/-- Generic coupled curvature identity for a jointly concave logarithmic kernel
`G(η, σ)` coupled to a multi-species Nernst boundary layer. -/
theorem coupled_curvature_identity
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {b : Fin q → ℝ} {g g' : ℝ}
    (_hu : 0 < u)
    (_hjL : ∀ k, 0 < jL k)
    (_hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (_hb : ∀ k, 0 ≤ b k)
    (hD : 0 < coupledD b (boundaryRatio jL (j η)))
    (hcouple : ∀ t, Real.log (j t) = G t (logBoundary σb jL (j t)))
    (_hb_def : ∀ k, b k = partialSigma G η (logBoundary σb jL (j η)) k)
    (_hH : ∀ v : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundary σb jL (j η)) v ≤ 0)
    (_hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundary σb jL (j s))) t)
        (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, b k * (-g' * boundaryRatio jL (j η) k
            - g ^ 2 * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η
      = (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          - g ^ 2 * ∑ k, b k * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))
        / coupledD b (boundaryRatio jL (j η)) := by
  let σ : Fin q → ℝ := logBoundary σb jL (j η)
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let H : ℝ := hessianQuad G η σ (coupledDir g r)
  let S : ℝ := ∑ k, b k * r k
  let T : ℝ := ∑ k, b k * r k * (1 + r k)
  let X : ℝ := deriv (fun t => deriv (fun s => Real.log (j s)) t) η
  let F : ℝ → ℝ := fun t => G t (logBoundary σb jL (j t))
  let L : ℝ → ℝ := fun t => Real.log (j t)
  let V : ℝ := H + ∑ k, b k * (-g' * r k - g ^ 2 * r k * (1 + r k))
  have hEqFL : L =ᶠ[𝓝 η] F := Filter.Eventually.of_forall hcouple
  have hderder : deriv (deriv L) η = deriv (deriv F) η := hEqFL.deriv.deriv_eq
  have hF2V : HasDerivAt (deriv F) V η := by
    simpa [F, V, H, σ, r] using hF2
  have hXeqV : X = V := by
    dsimp [X, L]
    rw [hderder, hF2V.deriv]
  have hg'X : g' = X := hg'
  have hXeq : X = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := by
    calc X = V := hXeqV
      _ = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := by
        dsimp [V]
        rw [hg'X]
  have hsum_eq : (∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)))
      = -X * S - g ^ 2 * T := by
    have hterm : ∀ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k))
        = -X * (b k * r k) - g ^ 2 * (b k * r k * (1 + r k)) := by
      intro k; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hX_lin : X = H - X * S - g ^ 2 * T := by
    calc X = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := hXeq
      _ = H + (-X * S - g ^ 2 * T) := by rw [hsum_eq]
      _ = H - X * S - g ^ 2 * T := by ring
  have hD_eq : coupledD b r = 1 + S := by rfl
  have hXD : X * coupledD b r = H - g ^ 2 * T := by
    rw [hD_eq]
    nlinarith [hX_lin]
  have hDpos : 0 < coupledD b r := hD
  have hXD' : X = (H - g ^ 2 * T) / coupledD b r := by
    rw [eq_div_iff hDpos.ne']
    exact hXD
  simpa [X, H, T, σ, r] using hXD'

/-- Generic coupled curvature nonpositivity under a negative-semidefinite Hessian. -/
theorem coupled_curvature_nonpos
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {b : Fin q → ℝ} {g g' : ℝ}
    (hu : 0 < u)
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hb : ∀ k, 0 ≤ b k)
    (hD : 0 < coupledD b (boundaryRatio jL (j η)))
    (hcouple : ∀ t, Real.log (j t) = G t (logBoundary σb jL (j t)))
    (hb_def : ∀ k, b k = partialSigma G η (logBoundary σb jL (j η)) k)
    (hH : ∀ v : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundary σb jL (j η)) v ≤ 0)
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundary σb jL (j s))) t)
        (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, b k * (-g' * boundaryRatio jL (j η) k
            - g ^ 2 * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  rw [coupled_curvature_identity hu hjL hjdom hb hD hcouple hb_def hH hg hg' hF2]
  apply div_nonpos_of_nonpos_of_nonneg _ hD.le
  have hHv : hessianQuad G η (logBoundary σb jL (j η))
      (coupledDir g (boundaryRatio jL (j η))) ≤ 0 :=
    hH _
  have hsum_nonneg : 0 ≤ ∑ k, b k * boundaryRatio jL (j η) k
      * (1 + boundaryRatio jL (j η) k) := by
    apply Finset.sum_nonneg
    intro k _
    have hr := boundaryRatio_nonneg hjL hjdom k
    have hbk := hb k
    nlinarith [mul_nonneg hbk hr, mul_nonneg (mul_nonneg hbk hr) hr]
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hprod : 0 ≤ g ^ 2 * ∑ k, b k * boundaryRatio jL (j η) k
      * (1 + boundaryRatio jL (j η) k) := mul_nonneg hg2 hsum_nonneg
  linarith

/-- Unicyclic multi-reactant instance of the coupled curvature theorem. -/
theorem unicyclic_coupled_curvature_nonpos
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ} {g g' : ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hcouple : ∀ t, Real.log (j t) = p.logFluxKernel t (logBoundary σb jL (j t)))
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hb_nonneg : ∀ k, 0 ≤ partialSigma p.logFluxKernel η
      (logBoundary σb jL (j η)) k)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
        (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
              * (-g' * boundaryRatio jL (j η) k
                - g ^ 2 * boundaryRatio jL (j η) k
                  * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let b : Fin q → ℝ := fun k => partialSigma p.logFluxKernel η
    (logBoundary σb jL (j η)) k
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => boundaryRatio_nonneg hjL hjdom k
  have hD : 0 < coupledD b r := by
    unfold coupledD
    have hsum : 0 ≤ ∑ k, b k * r k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hb_nonneg k) (hr_nonneg k)
    linarith
  have hH : ∀ v : Fin (q + 1) → ℝ,
      hessianQuad p.logFluxKernel η (logBoundary σb jL (j η)) v ≤ 0 := by
    intro v
    change hessianQuad (fun t s => Real.log (p.fluxAt t s))
      η (logBoundary σb jL (j η)) v ≤ 0
    exact unicyclic_logFlux_jointlyConcave p hu v
  have hbdef : ∀ k, b k = partialSigma p.logFluxKernel η
      (logBoundary σb jL (j η)) k := fun k => rfl
  have hF2' : HasDerivAt
      (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
          (coupledDir g r)
        + ∑ k, b k * (-g' * r k - g ^ 2 * r k * (1 + r k))) η := by
    simpa [b, r] using hF2
  exact coupled_curvature_nonpos (G := p.logFluxKernel) (u := p.u η (logBoundary σb jL (j η)))
    hu hjL hjdom (fun k => hb_nonneg k) hD hcouple hbdef hH hg hg'
    (by simpa [r] using hF2')

theorem coupled_curvature_identity_of_eventually
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {b : Fin q → ℝ} {g g' : ℝ}
    (_hu : 0 < u)
    (_hjL : ∀ k, 0 < jL k)
    (_hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (_hb : ∀ k, 0 ≤ b k)
    (hD : 0 < coupledD b (boundaryRatio jL (j η)))
    (hcouple : ∀ᶠ t in 𝓝 η, Real.log (j t) = G t (logBoundary σb jL (j t)))
    (_hb_def : ∀ k, b k = partialSigma G η (logBoundary σb jL (j η)) k)
    (_hH : ∀ v : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundary σb jL (j η)) v ≤ 0)
    (_hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundary σb jL (j s))) t)
        (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, b k * (-g' * boundaryRatio jL (j η) k
            - g ^ 2 * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η
      = (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          - g ^ 2 * ∑ k, b k * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))
        / coupledD b (boundaryRatio jL (j η)) := by
  let σ : Fin q → ℝ := logBoundary σb jL (j η)
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let H : ℝ := hessianQuad G η σ (coupledDir g r)
  let S : ℝ := ∑ k, b k * r k
  let T : ℝ := ∑ k, b k * r k * (1 + r k)
  let X : ℝ := deriv (fun t => deriv (fun s => Real.log (j s)) t) η
  let F : ℝ → ℝ := fun t => G t (logBoundary σb jL (j t))
  let L : ℝ → ℝ := fun t => Real.log (j t)
  let V : ℝ := H + ∑ k, b k * (-g' * r k - g ^ 2 * r k * (1 + r k))
  have hEqFL : L =ᶠ[𝓝 η] F := hcouple
  have hderder : deriv (deriv L) η = deriv (deriv F) η := hEqFL.deriv.deriv_eq
  have hF2V : HasDerivAt (deriv F) V η := by
    simpa [F, V, H, σ, r] using hF2
  have hXeqV : X = V := by
    dsimp [X, L]
    rw [hderder, hF2V.deriv]
  have hg'X : g' = X := hg'
  have hXeq : X = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := by
    calc X = V := hXeqV
      _ = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := by
        dsimp [V]
        rw [hg'X]
  have hsum_eq : (∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)))
      = -X * S - g ^ 2 * T := by
    have hterm : ∀ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k))
        = -X * (b k * r k) - g ^ 2 * (b k * r k * (1 + r k)) := by
      intro k; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hX_lin : X = H - X * S - g ^ 2 * T := by
    calc X = H + ∑ k, b k * (-X * r k - g ^ 2 * r k * (1 + r k)) := hXeq
      _ = H + (-X * S - g ^ 2 * T) := by rw [hsum_eq]
      _ = H - X * S - g ^ 2 * T := by ring
  have hD_eq : coupledD b r = 1 + S := by rfl
  have hXD : X * coupledD b r = H - g ^ 2 * T := by
    rw [hD_eq]
    nlinarith [hX_lin]
  have hDpos : 0 < coupledD b r := hD
  have hXD' : X = (H - g ^ 2 * T) / coupledD b r := by
    rw [eq_div_iff hDpos.ne']
    exact hXD
  simpa [X, H, T, σ, r] using hXD'

theorem coupled_curvature_nonpos_of_eventually
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {b : Fin q → ℝ} {g g' : ℝ}
    (hu : 0 < u)
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hb : ∀ k, 0 ≤ b k)
    (hD : 0 < coupledD b (boundaryRatio jL (j η)))
    (hcouple : ∀ᶠ t in 𝓝 η, Real.log (j t) = G t (logBoundary σb jL (j t)))
    (hb_def : ∀ k, b k = partialSigma G η (logBoundary σb jL (j η)) k)
    (hH : ∀ v : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundary σb jL (j η)) v ≤ 0)
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundary σb jL (j s))) t)
        (hessianQuad G η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, b k * (-g' * boundaryRatio jL (j η) k
            - g ^ 2 * boundaryRatio jL (j η) k
              * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  rw [coupled_curvature_identity_of_eventually hu hjL hjdom hb hD hcouple hb_def hH hg hg' hF2]
  apply div_nonpos_of_nonpos_of_nonneg _ hD.le
  have hHv : hessianQuad G η (logBoundary σb jL (j η))
      (coupledDir g (boundaryRatio jL (j η))) ≤ 0 :=
    hH _
  have hsum_nonneg : 0 ≤ ∑ k, b k * boundaryRatio jL (j η) k
      * (1 + boundaryRatio jL (j η) k) := by
    apply Finset.sum_nonneg
    intro k _
    have hr := boundaryRatio_nonneg hjL hjdom k
    have hbk := hb k
    nlinarith [mul_nonneg hbk hr, mul_nonneg (mul_nonneg hbk hr) hr]
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hprod : 0 ≤ g ^ 2 * ∑ k, b k * boundaryRatio jL (j η) k
      * (1 + boundaryRatio jL (j η) k) := mul_nonneg hg2 hsum_nonneg
  linarith

theorem smooth_j_deriv_facts {j : ℝ → ℝ} {η : ℝ}
    (hj_diff : ContDiffAt ℝ 2 j η) :
    HasDerivAt j (deriv j η) η ∧ HasDerivAt (deriv j) (deriv (deriv j) η) η ∧
      (∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) := by
  have hj1 : DifferentiableAt ℝ j η := hj_diff.differentiableAt (by norm_num)
  have hd : ContDiffAt ℝ 1 (deriv j) η := hj_diff.derivWithin (by norm_num)
  have hj2 : DifferentiableAt ℝ (deriv j) η := hd.differentiableAt_one
  have hev : ∀ᶠ t in 𝓝 η, ContDiffAt ℝ 2 j t := hj_diff.eventually (by simp)
  exact ⟨hj1.hasDerivAt, hj2.hasDerivAt,
    hev.mono (fun t ht => ht.differentiableAt (by norm_num))⟩

set_option maxHeartbeats 800000 in
theorem unicyclic_coupled_curvature_nonpos_of_smooth
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hjpos : 0 < j η)
    (hcouple : ∀ᶠ t in 𝓝 η, Real.log (j t) = p.logFluxKernel t (logBoundary σb jL (j t)))
    (hj_diff : ContDiffAt ℝ 2 j η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  obtain ⟨hj, hj2, hjdiff_ev⟩ := smooth_j_deriv_facts hj_diff
  let g : ℝ := deriv j η / j η
  let g' : ℝ := deriv (deriv j) η / j η - g ^ 2
  have hlog : HasDerivAt (fun t => Real.log (j t)) (deriv j η / j η) η :=
    hj.log hjpos.ne'
  have hg : g = deriv (fun t => Real.log (j t)) η := by
    dsimp [g]
    rw [hlog.deriv]
  have h2log : HasDerivAt (fun t => deriv (fun s => Real.log (j s)) t)
      (deriv (deriv j) η / j η - (deriv j η / j η) ^ 2) η :=
    hasDerivAt_deriv_log_j hjpos hj hj2 hjdiff_ev
  have hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η := by
    dsimp [g', g]
    rw [h2log.deriv]
  have hF2 := hasDerivAt_deriv_logFluxKernel_boundary p hu hjL hjdom hj hj2 hjdiff_ev
  have hF2' : HasDerivAt
      (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
          (coupledDir g (boundaryRatio jL (j η)))
        + ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
            * (-g' * boundaryRatio jL (j η) k
              - g ^ 2 * boundaryRatio jL (j η) k
                * (1 + boundaryRatio jL (j η) k))) η := by
    simpa [g, g'] using hF2
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let b : Fin q → ℝ := fun k => partialSigma p.logFluxKernel η
    (logBoundary σb jL (j η)) k
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => boundaryRatio_nonneg hjL hjdom k
  have hb : ∀ k, 0 ≤ b k := fun k => partialSigma_logFluxKernel_nonneg p hu k
  have hD : 0 < coupledD b r := by
    unfold coupledD
    have hsum : 0 ≤ ∑ k, b k * r k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hr_nonneg k)
    linarith
  have hH : ∀ v : Fin (q + 1) → ℝ,
      hessianQuad p.logFluxKernel η (logBoundary σb jL (j η)) v ≤ 0 := by
    intro v
    change hessianQuad (fun t s => Real.log (p.fluxAt t s))
      η (logBoundary σb jL (j η)) v ≤ 0
    exact unicyclic_logFlux_jointlyConcave p hu v
  have hbdef : ∀ k, b k = partialSigma p.logFluxKernel η
      (logBoundary σb jL (j η)) k := fun k => rfl
  have hF2'' : HasDerivAt
      (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η)) (coupledDir g r)
        + ∑ k, b k * (-g' * r k - g ^ 2 * r k * (1 + r k))) η := by
    simpa [b, r] using hF2'
  exact coupled_curvature_nonpos_of_eventually (G := p.logFluxKernel)
    (u := p.u η (logBoundary σb jL (j η))) hu hjL hjdom hb hD hcouple hbdef hH
    hg hg' hF2''

set_option maxHeartbeats 800000 in
theorem unicyclic_coupled_curvature_identity_of_smooth
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hjpos : 0 < j η)
    (hcouple : ∀ᶠ t in 𝓝 η, Real.log (j t) = p.logFluxKernel t (logBoundary σb jL (j t)))
    (hj_diff : ContDiffAt ℝ 2 j η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η
      = (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
            (coupledDir (deriv (fun t => Real.log (j t)) η)
              (boundaryRatio jL (j η)))
          - (deriv (fun t => Real.log (j t)) η) ^ 2
            * ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
                * boundaryRatio jL (j η) k
                * (1 + boundaryRatio jL (j η) k))
        / coupledD (fun k => partialSigma p.logFluxKernel η
              (logBoundary σb jL (j η)) k) (boundaryRatio jL (j η)) := by
  obtain ⟨hj, hj2, hjdiff_ev⟩ := smooth_j_deriv_facts hj_diff
  let g : ℝ := deriv (fun t => Real.log (j t)) η
  let g' : ℝ := deriv (fun t => deriv (fun s => Real.log (j s)) t) η
  have hlog : HasDerivAt (fun t => Real.log (j t)) (deriv j η / j η) η :=
    hj.log hjpos.ne'
  have hg0 : deriv j η / j η = g := by
    dsimp [g]; rw [hlog.deriv]
  have h2log : HasDerivAt (fun t => deriv (fun s => Real.log (j s)) t)
      (deriv (deriv j) η / j η - (deriv j η / j η) ^ 2) η :=
    hasDerivAt_deriv_log_j hjpos hj hj2 hjdiff_ev
  have hg0' : deriv (deriv j) η / j η - (deriv j η / j η) ^ 2 = g' := by
    dsimp [g']; rw [h2log.deriv]
  have hF2 := hasDerivAt_deriv_logFluxKernel_boundary p hu hjL hjdom hj hj2 hjdiff_ev
  have hF2' : HasDerivAt
      (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
          (coupledDir g (boundaryRatio jL (j η)))
        + ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
            * (-g' * boundaryRatio jL (j η) k
              - g ^ 2 * boundaryRatio jL (j η) k
                * (1 + boundaryRatio jL (j η) k))) η := by
    have hg0'' : deriv (deriv j) η / j η - g ^ 2 = g' := by
      rw [← hg0]; exact hg0'
    convert hF2 using 1
    · simp [hg0, hg0'']
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let b : Fin q → ℝ := fun k => partialSigma p.logFluxKernel η
    (logBoundary σb jL (j η)) k
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => boundaryRatio_nonneg hjL hjdom k
  have hb : ∀ k, 0 ≤ b k := fun k => partialSigma_logFluxKernel_nonneg p hu k
  have hD : 0 < coupledD b r := by
    unfold coupledD
    have hsum : 0 ≤ ∑ k, b k * r k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hr_nonneg k)
    linarith
  have hH : ∀ v : Fin (q + 1) → ℝ,
      hessianQuad p.logFluxKernel η (logBoundary σb jL (j η)) v ≤ 0 := by
    intro v
    change hessianQuad (fun t s => Real.log (p.fluxAt t s))
      η (logBoundary σb jL (j η)) v ≤ 0
    exact unicyclic_logFlux_jointlyConcave p hu v
  have hbdef : ∀ k, b k = partialSigma p.logFluxKernel η
      (logBoundary σb jL (j η)) k := fun k => rfl
  have hF2'' : HasDerivAt
      (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η)) (coupledDir g r)
        + ∑ k, b k * (-g' * r k - g ^ 2 * r k * (1 + r k))) η := by
    simpa [b, r] using hF2'
  exact coupled_curvature_identity_of_eventually (G := p.logFluxKernel)
    (u := p.u η (logBoundary σb jL (j η))) hu hjL hjdom hb hD hcouple hbdef hH
    rfl rfl hF2''

/-- All-electrochemical corollary (retaining explicit `hF2`): for the explicit
unicyclic kernel the reaction-order derivative `∂σ_k log flux` is automatically
nonnegative whenever `u > 0` (its Gibbs formula has only nonnegative terms), so
`hb_nonneg` is discharged automatically.  For the fully `hF2`-free smooth version
see `unicyclic_coupled_curvature_nonpos_of_smooth`. -/
theorem unicyclic_coupled_curvature_nonpos_all_echem
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ} {g g' : ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hcouple : ∀ t, Real.log (j t) = p.logFluxKernel t (logBoundary σb jL (j t)))
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
        (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
            (coupledDir g (boundaryRatio jL (j η)))
          + ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
              * (-g' * boundaryRatio jL (j η) k
                - g ^ 2 * boundaryRatio jL (j η) k
                  * (1 + boundaryRatio jL (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 :=
  unicyclic_coupled_curvature_nonpos p hu hjL hjdom hcouple hg hg'
    (fun k => partialSigma_logFluxKernel_nonneg p hu k) hF2


end
end FormalChemResearch.ElectrocatalysisLimits
