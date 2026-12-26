module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: multi-species Nernst boundary layer and implicit differentiation, part 2.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportBoundary1

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations

noncomputable section

theorem hasDerivAt_deriv_logFluxKernel_boundary_raw
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ} {j' j'' : ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    let σ := logBoundary σb jL (j η)
    let g := j' / j η
    let g' := j'' / j η - g ^ 2
    let r := boundaryRatio jL (j η)
    let σ1 : Fin q → ℝ := fun k => -g * r k
    let σ2 : Fin q → ℝ := fun k => -g' * r k - g ^ 2 * r k * (1 + r k)
    let U0 := p.u η σ
    let U1 := p.nTotal * p.f + ∑ k, p.N k * σ1 k
    let U2 := ∑ k, p.N k * σ2 k
    let A : Fin m × Fin m → ℝ := fun l =>
      p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
        - ∑ k, p.slopeY l.1 l.2 k * σ k
    let A1 : Fin m × Fin m → ℝ := fun l =>
      -(p.slopeX l.1 l.2 * p.f) - ∑ k, p.slopeY l.1 l.2 k * σ1 k
    let A2 : Fin m × Fin m → ℝ := fun l =>
      -∑ k, p.slopeY l.1 l.2 k * σ2 k
    HasDerivAt (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (U2 / (Real.exp U0 - 1)
        - Real.exp U0 * U1 ^ 2 / (Real.exp U0 - 1) ^ 2
        - (((∑ l : Fin m × Fin m, Real.exp (A l) * (A2 l + A1 l ^ 2))
              * (∑ l : Fin m × Fin m, Real.exp (A l))
            - (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l) ^ 2)
          / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2)) η := by
  intro σ g g' r σ1 σ2 U0 U1 U2 A A1 A2
  let σfun : Fin q → ℝ → ℝ := fun k t => logBoundary σb jL (j t) k
  let Ufun : ℝ → ℝ := fun t => p.u t (logBoundary σb jL (j t))
  let Afun : Fin m × Fin m → ℝ → ℝ := fun l t =>
    p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * t
      - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j t) k
  have hdom_ev : ∀ᶠ t in 𝓝 η, ∀ k, 0 < j t ∧ j t < jL k := by
    rw [Filter.eventually_all]
    intro k
    exact (hj.continuousAt.eventually (Ioi_mem_nhds (hjdom k).1)).and
      (hj.continuousAt.eventually (Iio_mem_nhds (hjdom k).2))
  have hUfun_eq : Ufun = fun t => p.nTotal * p.f * t
      + ∑ k, p.N k * logBoundary σb jL (j t) k := by
    funext t; rfl
  have hU1 : HasDerivAt Ufun U1 η := by
    have hlin : HasDerivAt (fun t : ℝ => p.nTotal * p.f * t) (p.nTotal * p.f) η := by
      simpa using (hasDerivAt_id η).const_mul (p.nTotal * p.f)
    have hsum := hasDerivAt_lincomb_logBoundary (σb := σb) (c := p.N) hjL hjdom hj
    have h := hlin.add hsum
    have h' : HasDerivAt (fun t => p.nTotal * p.f * t
        + ∑ k, p.N k * logBoundary σb jL (j t) k)
        (p.nTotal * p.f + ∑ k, p.N k * (-(j' / j η) * boundaryRatio jL (j η) k)) η := by
      refine h.congr_deriv ?_
      rw [sum_mul_neg_mul (c := p.N) (a := fun _ => j' / j η)
        (r := fun k => boundaryRatio jL (j η) k)]
    rw [hUfun_eq]
    simpa [U1, σ1, g, r] using h'
  have hUderiv_eq : (fun t => deriv Ufun t) =ᶠ[𝓝 η]
      fun t => p.nTotal * p.f
        + ∑ k, p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k) := by
    filter_upwards [hdom_ev, hjdiff] with t hdom htdiff
    have hlin : HasDerivAt (fun s : ℝ => p.nTotal * p.f * s) (p.nTotal * p.f) t := by
      simpa using (hasDerivAt_id t).const_mul (p.nTotal * p.f)
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun s => p.N k * logBoundary σb jL (j s) k)
          (p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      intro k _
      exact (hasDerivAt_logBoundary_comp hjL hdom htdiff.hasDerivAt k).const_mul (p.N k)
    have hsum := HasDerivAt.fun_sum hterm
    have h := hlin.add hsum
    have h' : HasDerivAt (fun s => p.nTotal * p.f * s
        + ∑ k, p.N k * logBoundary σb jL (j s) k)
        (p.nTotal * p.f + ∑ k, p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      refine h.congr_deriv ?_
      rw [sum_mul_neg_mul (c := p.N) (a := fun _ => deriv j t / j t)
        (r := fun k => boundaryRatio jL (j t) k)]
    rw [hUfun_eq]
    exact h'.deriv
  have hU2 : HasDerivAt (deriv Ufun) U2 η := by
    have hslope := hasDerivAt_lincomb_boundary_slope (c := p.N) hjL hjdom hj hj2
    have hconst := hasDerivAt_const (x := η) (p.nTotal * p.f)
    have h := hconst.add hslope
    have h' : HasDerivAt (fun t => p.nTotal * p.f
        + ∑ k, p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) U2 η := by
      refine h.congr_deriv ?_
      simp [U2, σ2, g', g, r]
    exact h'.congr_of_eventuallyEq hUderiv_eq
  have hUdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ Ufun t := by
    filter_upwards [hdom_ev, hjdiff] with t hdom htdiff
    have hlin : HasDerivAt (fun s : ℝ => p.nTotal * p.f * s) (p.nTotal * p.f) t := by
      simpa using (hasDerivAt_id t).const_mul (p.nTotal * p.f)
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun s => p.N k * logBoundary σb jL (j s) k)
          (p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      intro k _
      exact (hasDerivAt_logBoundary_comp hjL hdom htdiff.hasDerivAt k).const_mul (p.N k)
    have hsum := HasDerivAt.fun_sum hterm
    have h := hlin.add hsum
    have h' : HasDerivAt (fun s => p.nTotal * p.f * s
        + ∑ k, p.N k * logBoundary σb jL (j s) k)
        (p.nTotal * p.f + ∑ k, p.N k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      refine h.congr_deriv ?_
      rw [sum_mul_neg_mul (c := p.N) (a := fun _ => deriv j t / j t)
        (r := fun k => boundaryRatio jL (j t) k)]
    rw [hUfun_eq]
    exact h'.differentiableAt
  have hA1 : ∀ l, HasDerivAt (Afun l) (A1 l) η := by
    intro l
    have hlin : HasDerivAt (fun t : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * t)
        (-(p.slopeX l.1 l.2 * p.f)) η := by
      have h1 : HasDerivAt (fun t : ℝ => p.slopeX l.1 l.2 * p.f * t)
          (p.slopeX l.1 l.2 * p.f) η := by
        simpa using (hasDerivAt_id η).const_mul (p.slopeX l.1 l.2 * p.f)
      have h2 := (hasDerivAt_const (x := η) (p.logTerm0 l.1 l.2)).sub h1
      have hfun : (fun t : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * t)
          = (fun _ : ℝ => p.logTerm0 l.1 l.2) - fun t : ℝ => p.slopeX l.1 l.2 * p.f * t := by
        funext t; simp [Pi.sub_apply]
      rw [hfun]
      simpa [zero_sub] using h2
    have hsum := hasDerivAt_lincomb_logBoundary (σb := σb) (c := fun k => p.slopeY l.1 l.2 k)
      hjL hjdom hj
    have h := hlin.sub hsum
    have h' : HasDerivAt (fun t => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * t)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j t) k) (A1 l) η := by
      refine h.congr_deriv ?_
      simp [A1, σ1, g, r]
    have hfun : Afun l = fun t => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * t)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j t) k := by
      funext t; rfl
    rw [hfun]
    exact h'
  have hAderiv_eq : ∀ l, (fun t => deriv (Afun l) t) =ᶠ[𝓝 η]
      fun t => -(p.slopeX l.1 l.2 * p.f)
        - ∑ k, p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k) := by
    intro l
    filter_upwards [hdom_ev, hjdiff] with t hdom htdiff
    have hlin : HasDerivAt (fun s : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        (-(p.slopeX l.1 l.2 * p.f)) t := by
      have h1 : HasDerivAt (fun s : ℝ => p.slopeX l.1 l.2 * p.f * s)
          (p.slopeX l.1 l.2 * p.f) t := by
        simpa using (hasDerivAt_id t).const_mul (p.slopeX l.1 l.2 * p.f)
      have h2 := (hasDerivAt_const (x := t) (p.logTerm0 l.1 l.2)).sub h1
      have hfun : (fun s : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
          = (fun _ : ℝ => p.logTerm0 l.1 l.2) - fun s : ℝ => p.slopeX l.1 l.2 * p.f * s := by
        funext s; simp [Pi.sub_apply]
      rw [hfun]
      simpa [zero_sub] using h2
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun s => p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k)
          (p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      intro k _
      exact (hasDerivAt_logBoundary_comp hjL hdom htdiff.hasDerivAt k).const_mul
        (p.slopeY l.1 l.2 k)
    have hsum := HasDerivAt.fun_sum hterm
    have h := hlin.sub hsum
    have h' : HasDerivAt (fun s => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k)
        (-(p.slopeX l.1 l.2 * p.f)
          - ∑ k, p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t :=
      h
    have hfun : Afun l = fun s => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k := by
      funext s; rfl
    rw [hfun]
    exact h'.deriv
  have hA2 : ∀ l, HasDerivAt (deriv (Afun l)) (A2 l) η := by
    intro l
    have hslope := hasDerivAt_lincomb_boundary_slope (c := fun k => p.slopeY l.1 l.2 k)
      hjL hjdom hj hj2
    have hconst := hasDerivAt_const (x := η) (-(p.slopeX l.1 l.2 * p.f))
    have h := hconst.sub hslope
    have h' : HasDerivAt (fun t => -(p.slopeX l.1 l.2 * p.f)
        - ∑ k, p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k))
        (A2 l) η := by
      refine h.congr_deriv ?_
      simp [A2, σ2, g', g, r]
    exact h'.congr_of_eventuallyEq (hAderiv_eq l)
  have hAdiff : ∀ l, ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ (Afun l) t := by
    intro l
    filter_upwards [hdom_ev, hjdiff] with t hdom htdiff
    have hlin : HasDerivAt (fun s : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        (-(p.slopeX l.1 l.2 * p.f)) t := by
      have h1 : HasDerivAt (fun s : ℝ => p.slopeX l.1 l.2 * p.f * s)
          (p.slopeX l.1 l.2 * p.f) t := by
        simpa using (hasDerivAt_id t).const_mul (p.slopeX l.1 l.2 * p.f)
      have h2 := (hasDerivAt_const (x := t) (p.logTerm0 l.1 l.2)).sub h1
      have hfun : (fun s : ℝ => p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
          = (fun _ : ℝ => p.logTerm0 l.1 l.2) - fun s : ℝ => p.slopeX l.1 l.2 * p.f * s := by
        funext s; simp [Pi.sub_apply]
      rw [hfun]
      simpa [zero_sub] using h2
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun s => p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k)
          (p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      intro k _
      exact (hasDerivAt_logBoundary_comp hjL hdom htdiff.hasDerivAt k).const_mul
        (p.slopeY l.1 l.2 k)
    have hsum := HasDerivAt.fun_sum hterm
    have h := hlin.sub hsum
    have h' : HasDerivAt (fun s => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k)
        (-(p.slopeX l.1 l.2 * p.f)
          - ∑ k, p.slopeY l.1 l.2 k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t :=
      h
    have hfun : Afun l = fun s => (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * s)
        - ∑ k, p.slopeY l.1 l.2 k * logBoundary σb jL (j s) k := by
      funext s; rfl
    rw [hfun]
    exact h'.differentiableAt
  have hu0 : 0 < U0 := by simpa [U0, σ] using hu
  have hUpos_ev : ∀ᶠ t in 𝓝 η, 0 < Ufun t :=
    hU1.continuousAt.eventually (lt_mem_nhds (by simpa [Ufun, U0, σ] using hu))
  have hF_eq : (fun t => p.logFluxKernel t (logBoundary σb jL (j t)))
      =ᶠ[𝓝 η] fun t => Real.log (1 - Real.exp (-(Ufun t)))
        - Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l t)) := by
    filter_upwards [hUpos_ev] with t ht
    have hnum_pos : 0 < 1 - Real.exp (-(Ufun t)) := by
      have hlt : Real.exp (-(Ufun t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
      linarith
    have hden_eq_t : p.denom t (logBoundary σb jL (j t))
        = ∑ l : Fin m × Fin m, Real.exp (Afun l t) := by
      unfold ReactantCycleParams.denom ReactantCycleParams.termExp
      rw [Fintype.sum_prod_type]
    have hden_pos : 0 < ∑ l : Fin m × Fin m, Real.exp (Afun l t) := by
      rw [← hden_eq_t]; exact p.denom_pos _ _
    unfold ReactantCycleParams.logFluxKernel ReactantCycleParams.fluxAt
    change Real.log ((1 - Real.exp (-(Ufun t)))
        / p.denom t (logBoundary σb jL (j t))) = _
    rw [hden_eq_t, Real.log_div hnum_pos.ne' hden_pos.ne']
  have hφdiff : ∀ᶠ t in 𝓝 η,
      DifferentiableAt ℝ (fun s => Real.log (1 - Real.exp (-(Ufun s)))) t := by
    filter_upwards [hUdiff, hUpos_ev] with t htU htp
    exact (hasDerivAt_log_one_sub_exp_neg_comp htU.hasDerivAt htp).differentiableAt
  have hZdiff : ∀ᶠ t in 𝓝 η,
      DifferentiableAt ℝ (fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s))) t := by
    have hall := Filter.eventually_all.mpr hAdiff
    filter_upwards [hall] with t htA
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m × Fin m)),
        HasDerivAt (fun s => Real.exp (Afun l s))
          (Real.exp (Afun l t) * deriv (Afun l) t) t := by
      intro l _
      exact (htA l).hasDerivAt.exp
    have hZ := HasDerivAt.fun_sum hterm
    have hZpos : 0 < ∑ l : Fin m × Fin m, Real.exp (Afun l t) :=
      Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
    exact (hZ.log hZpos.ne').differentiableAt
  have hφ : HasDerivAt (fun t => deriv (fun s => Real.log (1 - Real.exp (-(Ufun s)))) t)
      (U2 / (Real.exp U0 - 1)
        - Real.exp U0 * U1 ^ 2 / (Real.exp U0 - 1) ^ 2) η := by
    have h := hasDerivAt_deriv_log_one_sub_exp_neg_comp (U := Ufun) (U' := U1)
      (U'' := U2) (η := η) (by simpa [U0] using hu0) hU1 hU2 hUdiff
    simpa [U0] using h
  have hZ := hasDerivAt_deriv_log_sum_exp_comp (A := Afun) (A1 := A1) (A2 := A2) hA1 hA2 hAdiff
  have hZ' : HasDerivAt (fun t => deriv (fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s))) t)
      (((∑ l : Fin m × Fin m, Real.exp (A l) * (A2 l + A1 l ^ 2))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2) η := by
    simpa [Afun, A] using hZ
  have hderiv_eq : (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      =ᶠ[𝓝 η] fun t => deriv (fun s => Real.log (1 - Real.exp (-(Ufun s)))) t
        - deriv (fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s))) t := by
    filter_upwards [hF_eq.deriv, hφdiff, hZdiff] with t hFt hφd hZd
    have hdsub : deriv (fun s => Real.log (1 - Real.exp (-(Ufun s)))
          - Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s))) t
        = deriv (fun s => Real.log (1 - Real.exp (-(Ufun s)))) t
          - deriv (fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s))) t := by
      have h := deriv_sub hφd hZd
      have hfun : (fun s => Real.log (1 - Real.exp (-(Ufun s)))
            - Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s)))
          = (fun s => Real.log (1 - Real.exp (-(Ufun s))))
            - fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (Afun l s)) := by
        funext s; simp [Pi.sub_apply]
      rw [hfun]
      exact h
    rw [hFt, hdsub]
  have hdiff := (hφ.sub hZ').congr_of_eventuallyEq hderiv_eq
  simpa [sub_sub] using hdiff

/-- Implicit differentiation through the Nernst boundary layer: if
`ln j = G(η, σ(η))` with `σ_k(η) = σ_{b,k} + log(1 - j(η)/j_{L,k})`, then
`d(ln j)/dη = G_η / D` where `D = 1 + Σ_k (∂G/∂σ_k) r_k`. -/
theorem hasDerivAt_logFlux_implicit
    {q : ℕ} {G : LogFluxKernel q} {η : ℝ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' G' : ℝ}
    (_hjL : ∀ k, 0 < jL k)
    (hjpos : 0 < j η) (_hjlt : ∀ k, j η < jL k)
    (hj : HasDerivAt j j' η)
    (hG : HasDerivAt (fun t => G t (logBoundary σb jL (j t))) G' η)
    (hchain : G' = partialEta G η (logBoundary σb jL (j η))
        + ∑ k, partialSigma G η (logBoundary σb jL (j η)) k
            * (-(j' / j η) * boundaryRatio jL (j η) k))
    (hD : 0 < 1 + ∑ k, partialSigma G η (logBoundary σb jL (j η)) k
            * boundaryRatio jL (j η) k)
    (hlog : ∀ᶠ t in 𝓝 η, Real.log (j t) = G t (logBoundary σb jL (j t))) :
    HasDerivAt (fun t => Real.log (j t))
      (partialEta G η (logBoundary σb jL (j η))
        / (1 + ∑ k, partialSigma G η (logBoundary σb jL (j η)) k
            * boundaryRatio jL (j η) k)) η := by
  let σ : Fin q → ℝ := logBoundary σb jL (j η)
  let r : Fin q → ℝ := boundaryRatio jL (j η)
  let D : ℝ := 1 + ∑ k, partialSigma G η σ k * r k
  let Geta : ℝ := partialEta G η σ
  have hlogj : HasDerivAt (fun t => Real.log (j t)) (j' / j η) η :=
    hj.log hjpos.ne'
  have hGlog : HasDerivAt (fun t => Real.log (j t)) G' η :=
    hG.congr_of_eventuallyEq hlog
  have hun : j' / j η = G' := hlogj.unique hGlog
  have hchain' : G' = Geta + ∑ k, partialSigma G η σ k * (-(j' / j η) * r k) := by
    simpa [σ, r, Geta] using hchain
  let S : ℝ := ∑ k, partialSigma G η σ k * r k
  have hsum_factor : (∑ k, partialSigma G η σ k * (-(j' / j η) * r k))
      = -(j' / j η) * S := by
    simp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hg_eq : j' / j η = Geta - (j' / j η) * S := by
    calc j' / j η = G' := hun
      _ = Geta + ∑ k, partialSigma G η σ k * (-(j' / j η) * r k) := hchain'
      _ = Geta - (j' / j η) * S := by rw [hsum_factor]; ring
  have hgD : (j' / j η) * D = Geta := by
    unfold D
    change (j' / j η) * (1 + S) = Geta
    nlinarith [hg_eq]
  have hDne : D ≠ 0 := hD.ne'
  have hgdiv : j' / j η = Geta / D := by
    rw [eq_div_iff hDne]
    exact hgD
  have hres := hlogj.congr_deriv hgdiv
  simpa [σ, r, D, Geta] using hres

/-- `D = 1 + Σ_k b_k r_k` for the coupled boundary-layer system. -/
def coupledD {q : ℕ} (b r : Fin q → ℝ) : ℝ := 1 + ∑ k, b k * r k

/-- Direction `v = (1, -g r)` in the `(η, σ)` Hessian coordinates. -/
def coupledDir {q : ℕ} (g : ℝ) (r : Fin q → ℝ) : Fin (q + 1) → ℝ :=
  fun i => Fin.cases (1 : ℝ) (fun k => -g * r k) i

set_option maxHeartbeats 800000 in
theorem raw_deriv_eq_hessian_add
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ) (g : ℝ) (r σ2 : Fin q → ℝ) :
    let σ1 : Fin q → ℝ := fun k => -g * r k
    let U0 := p.u η σ
    let U1 := p.nTotal * p.f + ∑ k, p.N k * σ1 k
    let U2 := ∑ k, p.N k * σ2 k
    let A : Fin m × Fin m → ℝ := fun l =>
      p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
        - ∑ k, p.slopeY l.1 l.2 k * σ k
    let A1 : Fin m × Fin m → ℝ := fun l =>
      -(p.slopeX l.1 l.2 * p.f) - ∑ k, p.slopeY l.1 l.2 k * σ1 k
    let A2 : Fin m × Fin m → ℝ := fun l =>
      -∑ k, p.slopeY l.1 l.2 k * σ2 k
    U2 / (Real.exp U0 - 1)
      - Real.exp U0 * U1 ^ 2 / (Real.exp U0 - 1) ^ 2
      - (((∑ l : Fin m × Fin m, Real.exp (A l) * (A2 l + A1 l ^ 2))
            * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2)
    = hessianQuad p.logFluxKernel η σ (coupledDir g r)
      + ∑ k, partialSigma p.logFluxKernel η σ k * σ2 k := by
  intro σ1 U0 U1 U2 A A1 A2
  rw [unicyclic_logFlux_hessianQuad_eq p hu (coupledDir g r)]
  rw [partialSigma_mul_sum_eq p hu σ2]
  have hv0 : coupledDir g r 0 = 1 := by simp [coupledDir]
  have hvk : ∀ k, coupledDir g r k.succ = σ1 k := by
    intro k; simp [coupledDir, σ1]
  have hA : ∀ l : Fin m × Fin m,
      p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
        - ∑ k, p.slopeY l.1 l.2 k * σ k = A l := fun l => rfl
  have hmline : ∀ l : Fin m × Fin m,
      p.slopeX l.1 l.2 * p.f * (coupledDir g r 0)
        + ∑ k, p.slopeY l.1 l.2 k * (coupledDir g r k.succ) = -A1 l := by
    intro l
    simp only [hv0, hvk, mul_one]
    dsimp [A1, σ1]
    ring
  have hUline : p.nTotal * p.f * (coupledDir g r 0)
      + ∑ k, p.N k * (coupledDir g r k.succ) = U1 := by
    simp only [hv0, hvk, mul_one]
    rfl
  simp only [hA, hmline, hUline]
  have hsq : ∀ l : Fin m × Fin m, (-A1 l) ^ 2 = (A1 l) ^ 2 := fun l => by ring
  simp only [hsq]
  have hlin : ∀ l : Fin m × Fin m, (-A1 l) * Real.exp (A l)
      = -(A1 l * Real.exp (A l)) := fun l => by ring
  simp only [hlin]
  rw [Finset.sum_neg_distrib]
  rw [neg_sq]
  have hZ : (∑ l : Fin m × Fin m, Real.exp (A l)) ≠ 0 := by
    have hpos : 0 < ∑ l : Fin m × Fin m, Real.exp (A l) :=
      Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
    exact hpos.ne'
  have hsumA1sq : (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l ^ 2)
      = (∑ l : Fin m × Fin m, A1 l ^ 2 * Real.exp (A l)) := by
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsumA1lin : (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l)
      = (∑ l : Fin m × Fin m, A1 l * Real.exp (A l)) := by
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsplit : (∑ l : Fin m × Fin m, Real.exp (A l) * (A2 l + A1 l ^ 2))
      = (∑ l : Fin m × Fin m, Real.exp (A l) * A2 l)
        + (∑ l : Fin m × Fin m, Real.exp (A l) * A1 l ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsumA2 : (∑ l : Fin m × Fin m, Real.exp (A l) * A2 l)
      = -(∑ l : Fin m × Fin m, Real.exp (A l)
          * (∑ k, p.slopeY l.1 l.2 k * σ2 k)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [A2]
    ring
  rw [hsplit, hsumA1sq, hsumA1lin, hsumA2]
  dsimp only [U0, U1, U2]
  have hE : Real.exp (p.u η σ) - 1 ≠ 0 := exp_sub_one_ne_zero hu
  field_simp [hZ, hE]
  ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_deriv_logFluxKernel_boundary
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ} {j' j'' : ℝ}
    (hu : 0 < p.u η (logBoundary σb jL (j η)))
    (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k)
    (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    HasDerivAt (fun t => deriv (fun s => p.logFluxKernel s (logBoundary σb jL (j s))) t)
      (hessianQuad p.logFluxKernel η (logBoundary σb jL (j η))
          (coupledDir (j' / j η) (boundaryRatio jL (j η)))
        + ∑ k, partialSigma p.logFluxKernel η (logBoundary σb jL (j η)) k
            * (-(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
              - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
                * (1 + boundaryRatio jL (j η) k))) η := by
  have hraw := hasDerivAt_deriv_logFluxKernel_boundary_raw p hu hjL hjdom hj hj2 hjdiff
  refine hraw.congr_deriv ?_
  exact raw_deriv_eq_hessian_add p hu (j' / j η) (boundaryRatio jL (j η))
    (fun k => -(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
      - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
        * (1 + boundaryRatio jL (j η) k))


end
end FormalChemResearch.ElectrocatalysisLimits
