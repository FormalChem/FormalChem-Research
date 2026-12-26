module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: multi-species Nernst boundary layer and implicit differentiation, part 1.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportCalculus
public import Chemlib.Electrochemistry.TafelIdentifiability.Foundations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations

noncomputable section

/-! ## Multi-species Nernst boundary layer and implicit differentiation (A3) -/

/-- Surface log-concentration `σ_k = σ_{b,k} + log(1 - j / j_{L,k})`. -/
def logBoundary {q : ℕ} (σb jL : Fin q → ℝ) (x : ℝ) : Fin q → ℝ :=
  fun k => σb k + Real.log (1 - x / jL k)

/-- Ratio `r_k = s_k/(1-s_k)` with `s_k = j/j_{L,k}`. -/
def boundaryRatio {q : ℕ} (jL : Fin q → ℝ) (x : ℝ) : Fin q → ℝ :=
  fun k => (x / jL k) / (1 - x / jL k)

theorem boundaryRatio_nonneg {q : ℕ} {jL : Fin q → ℝ} {x : ℝ}
    (hjL : ∀ k, 0 < jL k) (hx : ∀ k, 0 < x ∧ x < jL k) (k : Fin q) :
    0 ≤ boundaryRatio jL x k := by
  unfold boundaryRatio
  have hx0 : 0 < x := (hx k).1
  have hxlt : x < jL k := (hx k).2
  have hpos : 0 < x / jL k := div_pos hx0 (hjL k)
  have hlt1 : x / jL k < 1 := (div_lt_one (hjL k)).2 hxlt
  exact div_nonneg hpos.le (by linarith)

theorem partialSigma_logFluxKernel_nonneg
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ) (k : Fin q) :
    0 ≤ partialSigma p.logFluxKernel η σ k := by
  rw [partialSigma_logFluxKernel p hu k]
  apply add_nonneg
  · apply div_nonneg (p.N_nonneg k)
    have h : 1 < Real.exp (p.u η σ) := Real.one_lt_exp_iff.mpr hu
    linarith
  · apply div_nonneg
    · apply Finset.sum_nonneg
      intro l _
      exact mul_nonneg (p.slopeY_nonneg l.1 l.2 k) (Real.exp_pos _).le
    · exact (Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty).le

theorem exp_sub_one_ne_zero' {x : ℝ} (hx : 0 < x) :
    Real.exp x - 1 ≠ 0 := by
  have h : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

theorem exp_neg_smul_eq' {x : ℝ} :
    Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x

theorem hasDerivAt_deriv_log_one_sub_exp_neg_comp
    {U : ℝ → ℝ} {U' U'' η : ℝ}
    (hUη : 0 < U η)
    (hU : HasDerivAt U U' η)
    (hU' : HasDerivAt (deriv U) U'' η)
    (hUdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ U t) :
    HasDerivAt (fun t => deriv (fun s => Real.log (1 - Real.exp (-(U s)))) t)
      (U'' / (Real.exp (U η) - 1)
        - Real.exp (U η) * U' ^ 2 / (Real.exp (U η) - 1) ^ 2) η := by
  have hpos_ev : ∀ᶠ t in 𝓝 η, 0 < U t :=
    hU.continuousAt.eventually (lt_mem_nhds hUη)
  have heq : (fun t => deriv (fun s => Real.log (1 - Real.exp (-(U s)))) t)
      =ᶠ[𝓝 η] fun t => deriv U t / (Real.exp (U t) - 1) := by
    filter_upwards [hpos_ev, hUdiff] with t ht htdiff
    have hlin : HasDerivAt (fun s => -(U s)) (-(deriv U t)) t := htdiff.hasDerivAt.neg
    have hexp : HasDerivAt (fun s => Real.exp (-(U s)))
        (Real.exp (-(U t)) * (-(deriv U t))) t := hlin.exp
    have harg : HasDerivAt (fun s => 1 - Real.exp (-(U s)))
        (deriv U t * Real.exp (-(U t))) t := by
      have h := (hasDerivAt_const (x := t) (1 : ℝ)).sub hexp
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun s => Real.exp (-(U s)))
          = fun s => 1 - Real.exp (-(U s)) := by funext s; rfl
      rw [hfun] at h
      have hval : (0 : ℝ) - Real.exp (-(U t)) * (-(deriv U t))
          = deriv U t * Real.exp (-(U t)) := by ring
      rw [hval] at h
      exact h
    have hne : 1 - Real.exp (-(U t)) ≠ 0 := by
      have hlt : Real.exp (-(U t)) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      linarith
    have hlog := harg.log hne
    have hval : deriv U t * Real.exp (-(U t)) / (1 - Real.exp (-(U t)))
        = deriv U t / (Real.exp (U t) - 1) := by
      have hxne : Real.exp (U t) - 1 ≠ 0 := exp_sub_one_ne_zero' ht
      have hexpp : 0 < Real.exp (U t) := Real.exp_pos _
      rw [exp_neg_smul_eq']
      field_simp [hxne, hexpp.ne']
    rw [hlog.deriv, hval]
  have hq : HasDerivAt (fun t => deriv U t / (Real.exp (U t) - 1))
      (U'' / (Real.exp (U η) - 1)
        - Real.exp (U η) * U' ^ 2 / (Real.exp (U η) - 1) ^ 2) η := by
    have hden : HasDerivAt (fun t => Real.exp (U t) - 1) (Real.exp (U η) * U') η := by
      have h := hU.exp.sub_const 1
      simpa using h
    have hne : Real.exp (U η) - 1 ≠ 0 := exp_sub_one_ne_zero' hUη
    have hdiv := hU'.div hden hne
    have hderU : deriv U η = U' := hU.deriv
    convert hdiv using 1
    rw [hderU]
    field_simp [hne]
  exact hq.congr_of_eventuallyEq heq

theorem hasDerivAt_deriv_log_sum_exp_comp
    {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → ℝ → ℝ} {A1 A2 : ι → ℝ} {η : ℝ}
    (hA : ∀ l, HasDerivAt (A l) (A1 l) η)
    (hA1 : ∀ l, HasDerivAt (deriv (A l)) (A2 l) η)
    (hAdiff : ∀ l, ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ (A l) t) :
    HasDerivAt (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l s))) t)
      (((∑ l, Real.exp (A l η) * (A2 l + A1 l ^ 2)) * (∑ l, Real.exp (A l η))
          - (∑ l, Real.exp (A l η) * A1 l) ^ 2)
        / (∑ l, Real.exp (A l η)) ^ 2) η := by
  have hall : ∀ᶠ t in 𝓝 η, ∀ l, DifferentiableAt ℝ (A l) t := by
    rw [Filter.eventually_all]
    exact hAdiff
  have heq : (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l s))) t)
      =ᶠ[𝓝 η] fun t => (∑ l, Real.exp (A l t) * deriv (A l) t)
        / (∑ l, Real.exp (A l t)) := by
    filter_upwards [hall] with t htdiff
    have hZ : HasDerivAt (fun s => ∑ l, Real.exp (A l s))
        (∑ l, Real.exp (A l t) * deriv (A l) t) t := by
      have hterm : ∀ l ∈ (Finset.univ : Finset ι),
          HasDerivAt (fun s : ℝ => Real.exp (A l s))
            (Real.exp (A l t) * deriv (A l) t) t := by
        intro l _
        exact (htdiff l).hasDerivAt.exp
      exact HasDerivAt.fun_sum hterm
    have hZpos : 0 < ∑ l, Real.exp (A l t) :=
      Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
    exact (hZ.log hZpos.ne').deriv
  have hN : HasDerivAt (fun t => ∑ l, Real.exp (A l t) * deriv (A l) t)
      (∑ l, Real.exp (A l η) * (A2 l + A1 l ^ 2)) η := by
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ => Real.exp (A l t) * deriv (A l) t)
          (Real.exp (A l η) * (A2 l + A1 l ^ 2)) η := by
      intro l _
      have hexp := (hA l).exp
      have hprod := hexp.mul (hA1 l)
      have hderA : deriv (A l) η = A1 l := (hA l).deriv
      convert hprod using 1
      rw [hderA]
      ring
    exact HasDerivAt.fun_sum hterm
  have hZ : HasDerivAt (fun t => ∑ l, Real.exp (A l t))
      (∑ l, Real.exp (A l η) * A1 l) η := by
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ => Real.exp (A l t))
          (Real.exp (A l η) * A1 l) η := by
      intro l _
      exact (hA l).exp
    exact HasDerivAt.fun_sum hterm
  have hZpos : 0 < ∑ l, Real.exp (A l η) :=
    Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  have hq := hN.div hZ hZpos.ne'
  have hval : (∑ l, Real.exp (A l η) * (A2 l + A1 l ^ 2)) * (∑ l, Real.exp (A l η))
      - (∑ l, Real.exp (A l η) * deriv (A l) η) * (∑ l, Real.exp (A l η) * A1 l)
      = (∑ l, Real.exp (A l η) * (A2 l + A1 l ^ 2)) * (∑ l, Real.exp (A l η))
        - (∑ l, Real.exp (A l η) * A1 l) ^ 2 := by
    have : ∀ l, deriv (A l) η = A1 l := fun l => (hA l).deriv
    simp_rw [this]
    ring
  have hq' : HasDerivAt (fun t => (∑ l, Real.exp (A l t) * deriv (A l) t)
        / (∑ l, Real.exp (A l t)))
      (((∑ l, Real.exp (A l η) * (A2 l + A1 l ^ 2)) * (∑ l, Real.exp (A l η))
          - (∑ l, Real.exp (A l η) * A1 l) ^ 2)
        / (∑ l, Real.exp (A l η)) ^ 2) η := by
    apply hq.congr_deriv
    have hd : ∀ l, deriv (A l) η = A1 l := fun l => (hA l).deriv
    simp_rw [hd]
    ring
  exact hq'.congr_of_eventuallyEq heq


theorem hasDerivAt_gfun {j : ℝ → ℝ} {j' j'' η : ℝ}
    (hjpos : 0 < j η) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η) :
    HasDerivAt (fun t => deriv j t / j t)
      (j'' / j η - (j' / j η) ^ 2) η := by
  have hne : j η ≠ 0 := hjpos.ne'
  have hdiv := hj2.div hj hne
  have hder : deriv j η = j' := hj.deriv
  convert hdiv using 1
  rw [hder]
  field_simp [hne]

theorem deriv_log_j_eventually_eq {j : ℝ → ℝ} {j' η : ℝ}
    (hjpos : 0 < j η) (hj : HasDerivAt j j' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    (fun t => deriv (fun s => Real.log (j s)) t) =ᶠ[𝓝 η] fun t => deriv j t / j t := by
  have hpos_ev : ∀ᶠ t in 𝓝 η, 0 < j t :=
    hj.continuousAt.eventually (lt_mem_nhds hjpos)
  filter_upwards [hpos_ev, hjdiff] with t ht htdiff
  exact (htdiff.hasDerivAt.log ht.ne').deriv

theorem hasDerivAt_deriv_log_j {j : ℝ → ℝ} {j' j'' η : ℝ}
    (hjpos : 0 < j η) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    HasDerivAt (fun t => deriv (fun s => Real.log (j s)) t)
      (j'' / j η - (j' / j η) ^ 2) η :=
  (hasDerivAt_gfun hjpos hj hj2).congr_of_eventuallyEq
    (deriv_log_j_eventually_eq hjpos hj hjdiff)

theorem hasDerivAt_logBoundary_comp {q : ℕ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ}
    {j' η : ℝ} (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η) (k : Fin q) :
    HasDerivAt (fun t => logBoundary σb jL (j t) k)
      (-(j' / j η) * boundaryRatio jL (j η) k) η := by
  let sfun : ℝ → ℝ := fun t => j t / jL k
  have hs : HasDerivAt sfun (j' / jL k) η := hj.div_const (jL k)
  have hden : HasDerivAt (fun t => 1 - sfun t) (-(j' / jL k)) η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).sub hs
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - sfun) = fun t => 1 - sfun t := by funext t; rfl
    rw [hfun] at h
    simpa using h
  have hden_ne : 1 - sfun η ≠ 0 := by
    have hlt : sfun η < 1 := by
      dsimp [sfun]; rw [div_lt_one (hjL k)]; exact (hjdom k).2
    linarith
  have hlog := hden.log hden_ne
  have hval : -(j' / jL k) / (1 - sfun η)
      = -(j' / j η) * boundaryRatio jL (j η) k := by
    dsimp [sfun, boundaryRatio]
    field_simp [(hjL k).ne', (hjdom k).1.ne']
  have hlog' : HasDerivAt (fun t => Real.log (1 - sfun t))
      (-(j' / j η) * boundaryRatio jL (j η) k) η := hlog.congr_deriv hval
  have hconst : HasDerivAt (fun _ : ℝ => σb k) 0 η := hasDerivAt_const η (σb k)
  have hadd := hconst.add hlog'
  have hfun : (fun t => logBoundary σb jL (j t) k)
      = fun t => σb k + Real.log (1 - sfun t) := by
    funext t; simp [logBoundary, sfun]
  have hadd' : HasDerivAt (fun t => σb k + Real.log (1 - sfun t))
      (-(j' / j η) * boundaryRatio jL (j η) k) η := by
    convert hadd using 1
    ring
  rwa [hfun]

theorem hasDerivAt_boundaryRatio_comp {q : ℕ} {jL : Fin q → ℝ} {j : ℝ → ℝ}
    {j' η : ℝ} (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η) (k : Fin q) :
    HasDerivAt (fun t => boundaryRatio jL (j t) k)
      ((j' / j η) * boundaryRatio jL (j η) k
        * (1 + boundaryRatio jL (j η) k)) η := by
  let sfun : ℝ → ℝ := fun t => j t / jL k
  have hs : HasDerivAt sfun (j' / jL k) η := hj.div_const (jL k)
  have hden : HasDerivAt (fun t => 1 - sfun t) (-(j' / jL k)) η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).sub hs
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - sfun) = fun t => 1 - sfun t := by funext t; rfl
    rw [hfun] at h
    simpa using h
  have hden_ne : 1 - sfun η ≠ 0 := by
    have hlt : sfun η < 1 := by
      dsimp [sfun]; rw [div_lt_one (hjL k)]; exact (hjdom k).2
    linarith
  have hdiv := hs.div hden hden_ne
  have hfun : (fun t => boundaryRatio jL (j t) k)
      = fun t => sfun t / (1 - sfun t) := by
    funext t; simp [boundaryRatio, sfun]
  rw [hfun]
  convert hdiv using 1
  have hne2 : jL k - j η ≠ 0 := by linarith [(hjdom k).2]
  dsimp [sfun, boundaryRatio]
  field_simp [(hjL k).ne', (hjdom k).1.ne', hne2]
  ring

theorem deriv_logBoundary_eventually_eq {q : ℕ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' η : ℝ} (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) (k : Fin q) :
    (fun t => deriv (fun s => logBoundary σb jL (j s) k) t)
      =ᶠ[𝓝 η] fun t => -(deriv j t / j t) * boundaryRatio jL (j t) k := by
  have hjcont : ContinuousAt j η := hj.continuousAt
  have hdom_ev : ∀ᶠ t in 𝓝 η, ∀ k', 0 < j t ∧ j t < jL k' := by
    rw [Filter.eventually_all]
    intro k'
    exact (hjcont.eventually (Ioi_mem_nhds (hjdom k').1)).and
      (hjcont.eventually (Iio_mem_nhds (hjdom k').2))
  filter_upwards [hdom_ev, hjdiff] with t hdom_t htdiff
  have hder := hasDerivAt_logBoundary_comp (σb := σb) (j := j) (j' := deriv j t)
    hjL hdom_t htdiff.hasDerivAt k
  exact hder.deriv



theorem hasDerivAt_lincomb_logBoundary {q : ℕ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' η : ℝ} (c : Fin q → ℝ) (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η) :
    HasDerivAt (fun t => ∑ k, c k * logBoundary σb jL (j t) k)
      (∑ k, c k * (-(j' / j η) * boundaryRatio jL (j η) k)) η := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
      HasDerivAt (fun t => c k * logBoundary σb jL (j t) k)
        (c k * (-(j' / j η) * boundaryRatio jL (j η) k)) η := by
    intro k _
    exact (hasDerivAt_logBoundary_comp hjL hjdom hj k).const_mul (c k)
  exact HasDerivAt.fun_sum hterm

theorem hasDerivAt_lincomb_boundary_slope {q : ℕ} {jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' j'' η : ℝ} (c : Fin q → ℝ) (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η) :
    HasDerivAt (fun t => ∑ k, c k * (-(deriv j t / j t) * boundaryRatio jL (j t) k))
      (∑ k, c k * (-(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
        - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
          * (1 + boundaryRatio jL (j η) k))) η := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
      HasDerivAt (fun t => c k * (-(deriv j t / j t) * boundaryRatio jL (j t) k))
        (c k * (-(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
          - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
            * (1 + boundaryRatio jL (j η) k))) η := by
    intro k _
    have hg := hasDerivAt_gfun (hjdom k).1 hj hj2
    have hr := hasDerivAt_boundaryRatio_comp hjL hjdom hj k
    have hprod := hg.neg.mul hr
    have hval : (-(j'' / j η - (j' / j η) ^ 2)) * boundaryRatio jL (j η) k
        + ((-fun t => deriv j t / j t) η) * ((j' / j η) * boundaryRatio jL (j η) k
          * (1 + boundaryRatio jL (j η) k))
        = -(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
          - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
            * (1 + boundaryRatio jL (j η) k) := by
      simp only [Pi.neg_apply]
      rw [hj.deriv]
      ring
    exact (hprod.congr_deriv hval).const_mul (c k)
  exact HasDerivAt.fun_sum hterm

theorem hasDerivAt_deriv_logBoundary_comp {q : ℕ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' j'' η : ℝ} (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) (k : Fin q) :
    HasDerivAt (fun t => deriv (fun s => logBoundary σb jL (j s) k) t)
      (-(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
        - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
          * (1 + boundaryRatio jL (j η) k)) η := by
  have hg := hasDerivAt_gfun (hjdom k).1 hj hj2
  have hr := hasDerivAt_boundaryRatio_comp hjL hjdom hj k
  have hprod := hg.neg.mul hr
  have hval : (-(j'' / j η - (j' / j η) ^ 2)) * boundaryRatio jL (j η) k
      + ((-fun t => deriv j t / j t) η) * ((j' / j η) * boundaryRatio jL (j η) k
        * (1 + boundaryRatio jL (j η) k))
      = -(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
        - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
          * (1 + boundaryRatio jL (j η) k) := by
    simp only [Pi.neg_apply]
    rw [hj.deriv]
    ring
  have hprod' := hprod.congr_deriv hval
  exact hprod'.congr_of_eventuallyEq
    (deriv_logBoundary_eventually_eq hjL hjdom hj hjdiff k)

theorem hasDerivAt_deriv_lincomb_logBoundary {q : ℕ} {σb jL : Fin q → ℝ}
    {j : ℝ → ℝ} {j' j'' η : ℝ} (c : Fin q → ℝ) (hjL : ∀ k, 0 < jL k)
    (hjdom : ∀ k, 0 < j η ∧ j η < jL k) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    HasDerivAt (fun t => deriv (fun s => ∑ k, c k * logBoundary σb jL (j s) k) t)
      (∑ k, c k * (-(j'' / j η - (j' / j η) ^ 2) * boundaryRatio jL (j η) k
        - (j' / j η) ^ 2 * boundaryRatio jL (j η) k
          * (1 + boundaryRatio jL (j η) k))) η := by
  have hjcont : ContinuousAt j η := hj.continuousAt
  have hdom_ev : ∀ᶠ t in 𝓝 η, ∀ k, 0 < j t ∧ j t < jL k := by
    rw [Filter.eventually_all]
    intro k
    exact (hjcont.eventually (Ioi_mem_nhds (hjdom k).1)).and
      (hjcont.eventually (Iio_mem_nhds (hjdom k).2))
  have heq : (fun t => deriv (fun s => ∑ k, c k * logBoundary σb jL (j s) k) t)
      =ᶠ[𝓝 η] fun t => ∑ k, c k * (-(deriv j t / j t) * boundaryRatio jL (j t) k) := by
    filter_upwards [hdom_ev, hjdiff] with t hdom htdiff
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin q)),
        HasDerivAt (fun s => c k * logBoundary σb jL (j s) k)
          (c k * (-(deriv j t / j t) * boundaryRatio jL (j t) k)) t := by
      intro k _
      exact (hasDerivAt_logBoundary_comp hjL hdom htdiff.hasDerivAt k).const_mul (c k)
    exact (HasDerivAt.fun_sum hterm).deriv
  have hslope := hasDerivAt_lincomb_boundary_slope c hjL hjdom hj hj2
  exact hslope.congr_of_eventuallyEq heq


theorem hasDerivAt_log_one_sub_exp_neg_comp {U : ℝ → ℝ} {U' η : ℝ}
    (hU : HasDerivAt U U' η) (hpos : 0 < U η) :
    HasDerivAt (fun s => Real.log (1 - Real.exp (-(U s))))
      (U' / (Real.exp (U η) - 1)) η := by
  have hneg : HasDerivAt (fun s => -(U s)) (-U') η := hU.neg
  have hexp : HasDerivAt (fun s => Real.exp (-(U s)))
      (Real.exp (-(U η)) * (-U')) η := hneg.exp
  have harg : HasDerivAt (fun s => 1 - Real.exp (-(U s)))
      (U' * Real.exp (-(U η))) η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).sub hexp
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun s => Real.exp (-(U s)))
        = fun s => 1 - Real.exp (-(U s)) := by funext s; rfl
    rw [hfun] at h
    have hval : (0 : ℝ) - Real.exp (-(U η)) * (-U') = U' * Real.exp (-(U η)) := by ring
    rw [hval] at h
    exact h
  have hne : 1 - Real.exp (-(U η)) ≠ 0 := by
    have hlt : Real.exp (-(U η)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hlog := harg.log hne
  have hval : U' * Real.exp (-(U η)) / (1 - Real.exp (-(U η)))
      = U' / (Real.exp (U η) - 1) := by
    have hxne : Real.exp (U η) - 1 ≠ 0 := exp_sub_one_ne_zero hpos
    have hexpp : 0 < Real.exp (U η) := Real.exp_pos _
    rw [exp_neg_smul_eq]
    field_simp [hxne, hexpp.ne']
  exact hlog.congr_deriv hval

theorem hasDerivAt_log_sum_exp_comp {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → ℝ → ℝ} {A' : ι → ℝ} {η : ℝ}
    (hA : ∀ l, HasDerivAt (A l) (A' l) η) :
    HasDerivAt (fun t => Real.log (∑ l, Real.exp (A l t)))
      ((∑ l, Real.exp (A l η) * A' l) / (∑ l, Real.exp (A l η))) η := by
  have hZ : HasDerivAt (fun t => ∑ l, Real.exp (A l t))
      (∑ l, Real.exp (A l η) * A' l) η := by
    apply HasDerivAt.fun_sum
    intro l _
    exact (hA l).exp
  have hZpos : 0 < ∑ l, Real.exp (A l η) :=
    Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  exact (hZ.log hZpos.ne')

theorem sum_mul_neg_mul {ι : Type*} [Fintype ι] (c a r : ι → ℝ) :
    (∑ k, c k * (-a k * r k)) = -∑ k, c k * (a k * r k) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sum_slopeY_mul_sigma2 {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    (η : ℝ) (σ σ2 : Fin q → ℝ) :
    (∑ k, (∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k
          * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r)) * σ2 k)
      = ∑ l : Fin m × Fin m,
          Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r)
          * (∑ k, p.slopeY l.1 l.2 k * σ2 k) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem partialSigma_mul_sum_eq {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) (σ2 : Fin q → ℝ) :
    (∑ k, partialSigma p.logFluxKernel η σ k * σ2 k)
      = (∑ k, p.N k * σ2 k) / (Real.exp (p.u η σ) - 1)
        + (∑ l : Fin m × Fin m,
            Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
              - ∑ r, p.slopeY l.1 l.2 r * σ r)
            * (∑ k, p.slopeY l.1 l.2 k * σ2 k))
          / (∑ l : Fin m × Fin m,
              Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ r, p.slopeY l.1 l.2 r * σ r)) := by
  simp_rw [partialSigma_logFluxKernel p hu]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k, (p.N k / (Real.exp (p.u η σ) - 1)) * σ2 k)
      = (∑ k, p.N k * σ2 k) / (Real.exp (p.u η σ) - 1) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h2 : (∑ k, ((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k
        * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
          - ∑ r, p.slopeY l.1 l.2 r * σ r))
        / (∑ l : Fin m × Fin m, Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
          - ∑ r, p.slopeY l.1 l.2 r * σ r))) * σ2 k)
      = (∑ l : Fin m × Fin m,
          Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r)
          * (∑ k, p.slopeY l.1 l.2 k * σ2 k))
        / (∑ l : Fin m × Fin m,
            Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
              - ∑ r, p.slopeY l.1 l.2 r * σ r)) := by
    have hrew : (∑ k, ((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k
          * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r))
          / (∑ l : Fin m × Fin m, Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r))) * σ2 k)
        = (∑ k, (∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k
          * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r)) * σ2 k)
          / (∑ l : Fin m × Fin m, Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ r, p.slopeY l.1 l.2 r * σ r)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hrew, sum_slopeY_mul_sigma2]
  rw [h1, h2]

set_option maxHeartbeats 800000 in

end
end FormalChemResearch.ElectrocatalysisLimits
