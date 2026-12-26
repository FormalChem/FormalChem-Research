module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: calculus helpers for the coupled unicyclic kernel and joint concavity.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportCore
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

/-! ## Calculus helpers for the coupled unicyclic kernel (A3) -/

theorem hasDerivAt_affine (u a t : ℝ) :
    HasDerivAt (fun s : ℝ => u + s * a) a t := by
  have h := ((hasDerivAt_id t).const_mul a).const_add u
  simpa [mul_comm, mul_one] using h

theorem exp_neg_smul_eq {x : ℝ} :
    Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x

theorem exp_sub_one_ne_zero {x : ℝ} (hx : 0 < x) :
    Real.exp x - 1 ≠ 0 := by
  have h : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

theorem hasDerivAt_deriv_log_one_sub_exp_neg_line
    {u a : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => deriv (fun s => Real.log (1 - Real.exp (-(u + s * a)))) t)
      (-(Real.exp u / (Real.exp u - 1) ^ 2) * a ^ 2) 0 := by
  let f : ℝ → ℝ := fun s => Real.log (1 - Real.exp (-(u + s * a)))
  have hpos_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u + t * a := by
    have hcont : Continuous fun t : ℝ => u + t * a := by fun_prop
    have h0 : 0 < u + 0 * a := by simpa using hu
    simpa using hcont.continuousAt.eventually_mem (Ioi_mem_nhds h0)
  have hderiv_eq_eventually : (fun t => deriv f t)
      =ᶠ[𝓝 (0 : ℝ)] fun t => a / (Real.exp (u + t * a) - 1) := by
    filter_upwards [hpos_eventually] with t ht
    have hlin : HasDerivAt (fun s : ℝ => u + s * a) a t := hasDerivAt_affine u a t
    have hneg : HasDerivAt (fun s : ℝ => -(u + s * a)) (-a) t := hlin.neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(u + s * a)))
        (Real.exp (-(u + t * a)) * (-a)) t := hneg.exp
    have harg : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(u + s * a)))
        (a * Real.exp (-(u + t * a))) t := by
      have h := (hasDerivAt_const (x := t) (1 : ℝ)).sub hexp
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun s => Real.exp (-(u + s * a)))
          = fun s => 1 - Real.exp (-(u + s * a)) := by funext s; rfl
      rw [hfun] at h
      have hval : (0 : ℝ) - Real.exp (-(u + t * a)) * (-a) = a * Real.exp (-(u + t * a)) := by
        ring
      rw [hval] at h
      exact h
    have hne : 1 - Real.exp (-(u + t * a)) ≠ 0 := by
      have hlt : Real.exp (-(u + t * a)) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      linarith
    have hlog : HasDerivAt f
        ((a * Real.exp (-(u + t * a))) / (1 - Real.exp (-(u + t * a)))) t :=
      harg.log hne
    have hval : (a * Real.exp (-(u + t * a))) / (1 - Real.exp (-(u + t * a)))
        = a / (Real.exp (u + t * a) - 1) := by
      have hx : 0 < u + t * a := ht
      have hxne : Real.exp (u + t * a) - 1 ≠ 0 := exp_sub_one_ne_zero hx
      have hexp_pos : 0 < Real.exp (u + t * a) := Real.exp_pos _
      rw [exp_neg_smul_eq]
      field_simp [hxne, hexp_pos.ne']
    rw [hlog.deriv, hval]
  -- derivative of the simplified right-hand side
  have hq : HasDerivAt (fun t : ℝ => a / (Real.exp (u + t * a) - 1))
      (-(a * (Real.exp u * a)) / (Real.exp u - 1) ^ 2) 0 := by
    have hlin0 : HasDerivAt (fun s : ℝ => u + s * a) a 0 := hasDerivAt_affine u a 0
    have hexp0 : HasDerivAt (fun s : ℝ => Real.exp (u + s * a))
        (Real.exp (u + 0 * a) * a) 0 := hlin0.exp
    have hden : HasDerivAt (fun s : ℝ => Real.exp (u + s * a) - 1)
        (Real.exp u * a) 0 := by
      have h := hexp0.sub_const 1
      change HasDerivAt (fun s : ℝ => Real.exp (u + s * a) - 1) _ 0 at h
      simpa using h
    have hne : Real.exp (u + 0 * a) - 1 ≠ 0 := by
      simpa using exp_sub_one_ne_zero hu
    have hnum : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const 0 a
    have hdiv := hnum.div hden hne
    have hfun : ((fun _ : ℝ => a) / fun s => Real.exp (u + s * a) - 1)
        = fun t => a / (Real.exp (u + t * a) - 1) := by funext t; rfl
    rw [hfun] at hdiv
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hEq : (fun t => deriv f t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => a / (Real.exp (u + t * a) - 1) := hderiv_eq_eventually
  have hq' : HasDerivAt (fun t : ℝ => a / (Real.exp (u + t * a) - 1))
      (-(Real.exp u / (Real.exp u - 1) ^ 2) * a ^ 2) 0 := by
    apply hq.congr_deriv
    ring
  have hHas : HasDerivAt (fun t => deriv f t)
      (-(Real.exp u / (Real.exp u - 1) ^ 2) * a ^ 2) 0 :=
    hq'.congr_of_eventuallyEq hEq
  have hfun : (fun t => deriv (fun s => Real.log (1 - Real.exp (-(u + s * a)))) t)
      = fun t => deriv f t := rfl
  rw [hfun]
  exact hHas

theorem log_one_sub_exp_neg_line_curvature
    {u a : ℝ} (hu : 0 < u) :
    deriv (fun t => deriv (fun s => Real.log (1 - Real.exp (-(u + s * a)))) t) 0
      = -(Real.exp u / (Real.exp u - 1) ^ 2) * a ^ 2 :=
  (hasDerivAt_deriv_log_one_sub_exp_neg_line hu).deriv

theorem hasDerivAt_deriv_log_sum_exp_line
    {ι : Type*} [Fintype ι] [Nonempty ι] (A m : ι → ℝ) :
    HasDerivAt (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l - s * m l))) t)
      (((∑ l, (m l) ^ 2 * Real.exp (A l)) * (∑ l, Real.exp (A l))
          - (∑ l, m l * Real.exp (A l)) ^ 2) / (∑ l, Real.exp (A l)) ^ 2) 0 := by
  let B : ℝ → ℝ := fun t => ∑ l, Real.exp (A l - t * m l)
  let B1 : ℝ → ℝ := fun t => ∑ l, -(m l) * Real.exp (A l - t * m l)
  let B2 : ℝ → ℝ := fun t => ∑ l, (m l) ^ 2 * Real.exp (A l - t * m l)
  have hB_pos : ∀ t, 0 < B t := by
    intro t
    exact Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  have hB_deriv : ∀ t, HasDerivAt B (B1 t) t := by
    intro t
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s : ℝ => Real.exp (A l - s * m l))
          (Real.exp (A l - t * m l) * (-m l)) t := by
      intro l _
      have hlin : HasDerivAt (fun s : ℝ => A l - s * m l) (-m l) t := by
        have h := ((hasDerivAt_id t).const_mul (m l)).const_sub (A l)
        simpa [mul_comm, sub_eq_add_neg, add_comm] using h
      exact hlin.exp
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ l, Real.exp (A l - t * m l) * (-m l)) = B1 t := by
      unfold B1
      apply Finset.sum_congr rfl
      intro l _; ring
    rw [hval] at hsum
    exact hsum
  have hB1_deriv : ∀ t, HasDerivAt B1 (B2 t) t := by
    intro t
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s : ℝ => -(m l) * Real.exp (A l - s * m l))
          ((m l) ^ 2 * Real.exp (A l - t * m l)) t := by
      intro l _
      have hlin : HasDerivAt (fun s : ℝ => A l - s * m l) (-m l) t := by
        have h := ((hasDerivAt_id t).const_mul (m l)).const_sub (A l)
        simpa [mul_comm, sub_eq_add_neg, add_comm] using h
      have hexp := hlin.exp
      have hconst : HasDerivAt (fun _ : ℝ => -(m l)) 0 t := hasDerivAt_const t (-(m l))
      have hmul := hconst.mul hexp
      have hfun : ((fun _ : ℝ => -(m l)) * fun s : ℝ => Real.exp (A l - s * m l))
          = fun s : ℝ => -(m l) * Real.exp (A l - s * m l) := by funext s; rfl
      rw [hfun] at hmul
      have hval : (0 : ℝ) * Real.exp (A l - t * m l)
          + (-(m l)) * (Real.exp (A l - t * m l) * (-m l))
          = (m l) ^ 2 * Real.exp (A l - t * m l) := by ring
      rwa [hval] at hmul
    have hsum := HasDerivAt.fun_sum hterm
    change HasDerivAt B1 (B2 t) t at hsum
    exact hsum
  have hlog_deriv : ∀ t, deriv (fun s => Real.log (B s)) t = B1 t / B t := by
    intro t
    have hlog := (hB_deriv t).log (hB_pos t).ne'
    exact hlog.deriv
  have hquot : HasDerivAt (fun t => B1 t / B t)
      ((B2 0 * B 0 - B1 0 * B1 0) / (B 0) ^ 2) 0 :=
    (hB1_deriv 0).div (hB_deriv 0) (hB_pos 0).ne'
  have hEq : (fun t => deriv (fun s => Real.log (B s)) t)
      =ᶠ[𝓝 (0 : ℝ)] fun t => B1 t / B t := by
    filter_upwards with t
    exact hlog_deriv t
  have hHas : HasDerivAt (fun t => deriv (fun s => Real.log (B s)) t)
      ((B2 0 * B 0 - B1 0 * B1 0) / (B 0) ^ 2) 0 :=
    hquot.congr_of_eventuallyEq hEq
  have hB0 : B 0 = ∑ l, Real.exp (A l) := by
    unfold B; apply Finset.sum_congr rfl; intro l _; simp
  have hB10 : B1 0 = -(∑ l, m l * Real.exp (A l)) := by
    unfold B1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp
  have hB20 : B2 0 = ∑ l, (m l) ^ 2 * Real.exp (A l) := by
    unfold B2; apply Finset.sum_congr rfl; intro l _; simp
  have hval : ((B2 0 * B 0 - B1 0 * B1 0) / (B 0) ^ 2)
      = (((∑ l, (m l) ^ 2 * Real.exp (A l)) * (∑ l, Real.exp (A l))
          - (∑ l, m l * Real.exp (A l)) ^ 2) / (∑ l, Real.exp (A l)) ^ 2) := by
    rw [hB0, hB10, hB20]
    ring
  have hfun : (fun t => deriv (fun s => Real.log (B s)) t)
      = fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l - s * m l))) t := rfl
  rw [hfun]
  exact hHas.congr_deriv hval

theorem log_sum_exp_line_curvature
    {ι : Type*} [Fintype ι] [Nonempty ι] (A m : ι → ℝ) :
    deriv (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l - s * m l))) t) 0
      = ((∑ l, (m l) ^ 2 * Real.exp (A l)) * (∑ l, Real.exp (A l))
          - (∑ l, m l * Real.exp (A l)) ^ 2) / (∑ l, Real.exp (A l)) ^ 2 :=
  (hasDerivAt_deriv_log_sum_exp_line A m).deriv

theorem log_sum_exp_line_curvature_nonneg
    {ι : Type*} [Fintype ι] [Nonempty ι] (A m : ι → ℝ) :
    0 ≤ deriv (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l - s * m l))) t) 0 := by
  rw [log_sum_exp_line_curvature A m]
  have hBpos : 0 < ∑ l, Real.exp (A l) :=
    Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  apply div_nonneg _ (sq_nonneg _)
  -- Cauchy-Schwarz:
  set b : ι → ℝ := fun l => Real.exp (A l)
  set c : ι → ℝ := fun l => m l * Real.exp (A l)
  have hcs : (∑ l, c l) ^ 2 ≤ (∑ l, b l) * (∑ l, (m l) ^ 2 * b l) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (r := fun l => m l * Real.exp (A l))
      (f := fun l => b l)
      (g := fun l => (m l) ^ 2 * b l)
      (fun l _ => le_of_lt (Real.exp_pos (A l)))
      (fun l _ => by positivity)
      (fun l _ => by
        have : (m l * Real.exp (A l)) ^ 2 = Real.exp (A l) * ((m l)^2 * Real.exp (A l)) := by
          rw [mul_pow]; ring
        exact le_of_eq this)
    simpa [b, c, mul_comm, mul_left_comm, mul_assoc] using h
  have h1 : ∑ l, c l = ∑ l, m l * Real.exp (A l) := by rfl
  have h2 : ∑ l, b l = ∑ l, Real.exp (A l) := by rfl
  have h3 : ∑ l, (m l) ^ 2 * b l = ∑ l, (m l) ^ 2 * Real.exp (A l) := by rfl
  have hcs' : (∑ l, m l * Real.exp (A l)) ^ 2
      ≤ (∑ l, Real.exp (A l)) * (∑ l, (m l) ^ 2 * Real.exp (A l)) := by
    simpa [h1, h2, h3] using hcs
  nlinarith

theorem hasDerivAt_log_one_sub_exp_neg_affine
    {u a t : ℝ} (hpos : 0 < u + t * a) :
    HasDerivAt (fun s : ℝ => Real.log (1 - Real.exp (-(u + s * a))))
      (a / (Real.exp (u + t * a) - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ => u + s * a) a t := hasDerivAt_affine u a t
  have hneg : HasDerivAt (fun s : ℝ => -(u + s * a)) (-a) t := hlin.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(u + s * a)))
      (Real.exp (-(u + t * a)) * (-a)) t := hneg.exp
  have harg : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(u + s * a)))
      (a * Real.exp (-(u + t * a))) t := by
    have h := (hasDerivAt_const (x := t) (1 : ℝ)).sub hexp
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun s => Real.exp (-(u + s * a)))
        = fun s => 1 - Real.exp (-(u + s * a)) := by funext s; rfl
    rw [hfun] at h
    have hval : (0 : ℝ) - Real.exp (-(u + t * a)) * (-a) = a * Real.exp (-(u + t * a)) := by
      ring
    rw [hval] at h
    exact h
  have hne : 1 - Real.exp (-(u + t * a)) ≠ 0 := by
    have hlt : Real.exp (-(u + t * a)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hlog := harg.log hne
  have hval : a * Real.exp (-(u + t * a)) / (1 - Real.exp (-(u + t * a)))
      = a / (Real.exp (u + t * a) - 1) := by
    have hxne : Real.exp (u + t * a) - 1 ≠ 0 := exp_sub_one_ne_zero hpos
    have hexp_pos : 0 < Real.exp (u + t * a) := Real.exp_pos _
    rw [exp_neg_smul_eq]
    field_simp [hxne, hexp_pos.ne']
  exact hlog.congr_deriv hval

theorem hasDerivAt_log_sum_exp_affine
    {ι : Type*} [Fintype ι] [Nonempty ι] (A m : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (∑ l, Real.exp (A l - s * m l)))
      ((∑ l, -(m l) * Real.exp (A l - t * m l))
        / (∑ l, Real.exp (A l - t * m l))) t := by
  have hB_deriv : HasDerivAt (fun s : ℝ => ∑ l, Real.exp (A l - s * m l))
      (∑ l, -(m l) * Real.exp (A l - t * m l)) t := by
    have hterm : ∀ l ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun s : ℝ => Real.exp (A l - s * m l))
          (-(m l) * Real.exp (A l - t * m l)) t := by
      intro l _
      have hlin : HasDerivAt (fun s : ℝ => A l - s * m l) (-m l) t := by
        have h := ((hasDerivAt_id t).const_mul (m l)).const_sub (A l)
        simpa [mul_comm, sub_eq_add_neg, add_comm] using h
      have hexp := hlin.exp
      have hval : Real.exp (A l - t * m l) * (-m l)
          = -(m l) * Real.exp (A l - t * m l) := by ring
      simpa [hval] using hexp
    have hs := HasDerivAt.fun_sum hterm
    exact hs
  have hBpos : 0 < ∑ l, Real.exp (A l - t * m l) :=
    Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := hB_deriv.log hBpos.ne'
  simpa using hlog

theorem reactant_u_line {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    (η : ℝ) (σ : Fin q → ℝ) (v : Fin (q + 1) → ℝ) (t : ℝ) :
    p.u (η + t * v 0) (σ + fun k => t * v k.succ)
      = p.u η σ + t * (p.nTotal * p.f * v 0 + ∑ k, p.N k * v k.succ) := by
  unfold ReactantCycleParams.u
  have hsum : (∑ k, p.N k * (σ k + t * v k.succ))
      = (∑ k, p.N k * σ k) + t * ∑ k, p.N k * v k.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [Pi.add_apply]
  rw [hsum]
  ring

theorem reactant_denom_line {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    (η : ℝ) (σ : Fin q → ℝ) (v : Fin (q + 1) → ℝ) (t : ℝ) :
    p.denom (η + t * v 0) (σ + fun k => t * v k.succ)
      = ∑ l : Fin m × Fin m, Real.exp (
        (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
            - ∑ k, p.slopeY l.1 l.2 k * σ k)
          - t * (p.slopeX l.1 l.2 * p.f * v 0
            + ∑ k, p.slopeY l.1 l.2 k * v k.succ)) := by
  unfold ReactantCycleParams.denom ReactantCycleParams.termExp
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hsum : (∑ k, p.slopeY i j k * (σ k + t * v k.succ))
      = (∑ k, p.slopeY i j k * σ k)
        + t * ∑ k, p.slopeY i j k * v k.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [Pi.add_apply]
  rw [hsum]
  ring

set_option maxHeartbeats 800000 in
theorem unicyclic_logFlux_jointlyConcave
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ) :
    ∀ v : Fin (q + 1) → ℝ, hessianQuad (fun t s => Real.log (p.fluxAt t s)) η σ v ≤ 0 := by
  intro v
  let G : LogFluxKernel q := fun t s => Real.log (p.fluxAt t s)
  let u0 : ℝ := p.u η σ
  let aLine : ℝ := p.nTotal * p.f * v 0 + ∑ k, p.N k * v k.succ
  let A : Fin m × Fin m → ℝ := fun l =>
    p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
      - ∑ k, p.slopeY l.1 l.2 k * σ k
  let mLine : Fin m × Fin m → ℝ := fun l =>
    p.slopeX l.1 l.2 * p.f * v 0
      + ∑ k, p.slopeY l.1 l.2 k * v k.succ
  let g1 : ℝ → ℝ := fun t => Real.log (1 - Real.exp (-(u0 + t * aLine)))
  let g2 : ℝ → ℝ := fun t => Real.log (∑ l : Fin m × Fin m, Real.exp (A l - t * mLine l))
  have hpos_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u0 + t * aLine := by
    have hcont : Continuous fun t : ℝ => u0 + t * aLine := by fun_prop
    have h0 : 0 < u0 + 0 * aLine := by
      simp [u0, hu]
    simpa using hcont.continuousAt.eventually_mem (Ioi_mem_nhds h0)
  have hG_eq : (fun t : ℝ => G (η + t * v 0) (σ + fun k => t * v k.succ))
      =ᶠ[𝓝 (0 : ℝ)] fun t => g1 t - g2 t := by
    filter_upwards [hpos_eventually] with t ht
    have hu_t : p.u (η + t * v 0) (σ + fun k => t * v k.succ) = u0 + t * aLine := by
      simpa [u0, aLine] using reactant_u_line p η σ v t
    have hupt : 0 < p.u (η + t * v 0) (σ + fun k => t * v k.succ) := by
      rw [hu_t]; exact ht
    have hnum_pos : 0 < 1 - Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ))) := by
      have hlt : Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hupt)
      linarith
    have hden_pos : 0 < p.denom (η + t * v 0) (σ + fun k => t * v k.succ) :=
      p.denom_pos _ _
    dsimp only [G]
    rw [ReactantCycleParams.fluxAt, Real.log_div hnum_pos.ne' hden_pos.ne']
    have hden_t : p.denom (η + t * v 0) (σ + fun k => t * v k.succ)
        = ∑ l : Fin m × Fin m, Real.exp (A l - t * mLine l) := by
      simpa [A, mLine] using reactant_denom_line p η σ v t
    have hnum_t : 1 - Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ)))
        = 1 - Real.exp (-(u0 + t * aLine)) := by rw [hu_t]
    rw [hnum_t, hden_t]
  let f : ℝ → ℝ := fun s => G (η + s * v 0) (σ + fun k => s * v k.succ)
  have hHQ : hessianQuad G η σ v = deriv (fun t => deriv f t) 0 := rfl
  have hu0 : 0 < u0 := by simpa [u0] using hu
  -- differentiability of `g1` and `g2` near zero and derivative of their difference
  have hg1_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g1 t := by
    filter_upwards [hpos_eventually] with t ht
    simpa [g1] using (hasDerivAt_log_one_sub_exp_neg_affine
      (u := u0) (a := aLine) (t := t) ht).differentiableAt
  have hg2_diff : ∀ t : ℝ, DifferentiableAt ℝ g2 t := by
    intro t
    simpa [g2] using (hasDerivAt_log_sum_exp_affine A mLine t).differentiableAt
  have hsub_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => g1 s - g2 s) t = deriv g1 t - deriv g2 t := by
    filter_upwards [hg1_diff] with t ht
    have h := deriv_sub ht (hg2_diff t)
    simpa [Pi.sub_def] using h
  have hder_f : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => deriv g1 t - deriv g2 t := by
    filter_upwards [hG_eq.deriv, hsub_deriv] with t h1 h2
    rw [h1, h2]
  have hg1_has : HasDerivAt (fun t => deriv g1 t)
      (-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2) 0 := by
    simpa [g1] using hasDerivAt_deriv_log_one_sub_exp_neg_line
      (u := u0) (a := aLine) hu0
  have hg2_has : HasDerivAt (fun t => deriv g2 t)
      (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2) 0 := by
    simpa [g2] using hasDerivAt_deriv_log_sum_exp_line A mLine
  have hgg : HasDerivAt (fun t => deriv g1 t - deriv g2 t)
      ((-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2)
        - (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2)) 0 :=
    hg1_has.sub hg2_has
  have hsecond : deriv (fun t => deriv f t) 0
      = (-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2)
        - (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2) := by
    have hA : deriv (fun t => deriv f t) 0
        = deriv (fun t => deriv g1 t - deriv g2 t) 0 := by
      rw [hder_f.deriv_eq]
    rw [hA]
    exact hgg.deriv
  have hd1 : (-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2) ≤ 0 := by
    have hcoef : 0 ≤ Real.exp u0 / (Real.exp u0 - 1) ^ 2 := by positivity
    have hsq : 0 ≤ aLine ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hcoef hsq]
  have hd2 : 0 ≤ ((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2 := by
    rw [← log_sum_exp_line_curvature A mLine]
    exact log_sum_exp_line_curvature_nonneg A mLine
  change hessianQuad G η σ v ≤ 0
  rw [hHQ, hsecond]
  linarith

set_option maxHeartbeats 800000 in
theorem unicyclic_logFlux_hessianQuad_eq
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ) (v : Fin (q + 1) → ℝ) :
    hessianQuad p.logFluxKernel η σ v =
      (-(Real.exp (p.u η σ) / (Real.exp (p.u η σ) - 1) ^ 2) *
          (p.nTotal * p.f * v 0 + ∑ k, p.N k * v k.succ) ^ 2)
        - (((∑ l : Fin m × Fin m,
              (p.slopeX l.1 l.2 * p.f * v 0
                + ∑ k, p.slopeY l.1 l.2 k * v k.succ) ^ 2
              * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ k, p.slopeY l.1 l.2 k * σ k))
            * (∑ l : Fin m × Fin m,
              Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ k, p.slopeY l.1 l.2 k * σ k))
            - (∑ l : Fin m × Fin m,
              (p.slopeX l.1 l.2 * p.f * v 0
                + ∑ k, p.slopeY l.1 l.2 k * v k.succ)
              * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ k, p.slopeY l.1 l.2 k * σ k)) ^ 2)
          / (∑ l : Fin m × Fin m,
              Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ k, p.slopeY l.1 l.2 k * σ k)) ^ 2) := by
  let G : LogFluxKernel q := fun t s => Real.log (p.fluxAt t s)
  let u0 : ℝ := p.u η σ
  let aLine : ℝ := p.nTotal * p.f * v 0 + ∑ k, p.N k * v k.succ
  let A : Fin m × Fin m → ℝ := fun l =>
    p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
      - ∑ k, p.slopeY l.1 l.2 k * σ k
  let mLine : Fin m × Fin m → ℝ := fun l =>
    p.slopeX l.1 l.2 * p.f * v 0
      + ∑ k, p.slopeY l.1 l.2 k * v k.succ
  let g1 : ℝ → ℝ := fun t => Real.log (1 - Real.exp (-(u0 + t * aLine)))
  let g2 : ℝ → ℝ := fun t => Real.log (∑ l : Fin m × Fin m, Real.exp (A l - t * mLine l))
  have hpos_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u0 + t * aLine := by
    have hcont : Continuous fun t : ℝ => u0 + t * aLine := by fun_prop
    have h0 : 0 < u0 + 0 * aLine := by
      simp [u0, hu]
    simpa using hcont.continuousAt.eventually_mem (Ioi_mem_nhds h0)
  have hG_eq : (fun t : ℝ => G (η + t * v 0) (σ + fun k => t * v k.succ))
      =ᶠ[𝓝 (0 : ℝ)] fun t => g1 t - g2 t := by
    filter_upwards [hpos_eventually] with t ht
    have hu_t : p.u (η + t * v 0) (σ + fun k => t * v k.succ) = u0 + t * aLine := by
      simpa [u0, aLine] using reactant_u_line p η σ v t
    have hupt : 0 < p.u (η + t * v 0) (σ + fun k => t * v k.succ) := by
      rw [hu_t]; exact ht
    have hnum_pos : 0 < 1 - Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ))) := by
      have hlt : Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hupt)
      linarith
    have hden_pos : 0 < p.denom (η + t * v 0) (σ + fun k => t * v k.succ) :=
      p.denom_pos _ _
    dsimp only [G]
    rw [ReactantCycleParams.fluxAt, Real.log_div hnum_pos.ne' hden_pos.ne']
    have hden_t : p.denom (η + t * v 0) (σ + fun k => t * v k.succ)
        = ∑ l : Fin m × Fin m, Real.exp (A l - t * mLine l) := by
      simpa [A, mLine] using reactant_denom_line p η σ v t
    have hnum_t : 1 - Real.exp (-(p.u (η + t * v 0) (σ + fun k => t * v k.succ)))
        = 1 - Real.exp (-(u0 + t * aLine)) := by rw [hu_t]
    rw [hnum_t, hden_t]
  let f : ℝ → ℝ := fun s => G (η + s * v 0) (σ + fun k => s * v k.succ)
  have hHQ : hessianQuad G η σ v = deriv (fun t => deriv f t) 0 := rfl
  have hu0 : 0 < u0 := by simpa [u0] using hu
  have hg1_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g1 t := by
    filter_upwards [hpos_eventually] with t ht
    simpa [g1] using (hasDerivAt_log_one_sub_exp_neg_affine
      (u := u0) (a := aLine) (t := t) ht).differentiableAt
  have hg2_diff : ∀ t : ℝ, DifferentiableAt ℝ g2 t := by
    intro t
    simpa [g2] using (hasDerivAt_log_sum_exp_affine A mLine t).differentiableAt
  have hsub_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s => g1 s - g2 s) t = deriv g1 t - deriv g2 t := by
    filter_upwards [hg1_diff] with t ht
    have h := deriv_sub ht (hg2_diff t)
    simpa [Pi.sub_def] using h
  have hder_f : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => deriv g1 t - deriv g2 t := by
    filter_upwards [hG_eq.deriv, hsub_deriv] with t h1 h2
    rw [h1, h2]
  have hg1_has : HasDerivAt (fun t => deriv g1 t)
      (-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2) 0 := by
    simpa [g1] using hasDerivAt_deriv_log_one_sub_exp_neg_line
      (u := u0) (a := aLine) hu0
  have hg2_has : HasDerivAt (fun t => deriv g2 t)
      (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2) 0 := by
    simpa [g2] using hasDerivAt_deriv_log_sum_exp_line A mLine
  have hgg : HasDerivAt (fun t => deriv g1 t - deriv g2 t)
      ((-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2)
        - (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2)) 0 :=
    hg1_has.sub hg2_has
  have hsecond : deriv (fun t => deriv f t) 0
      = (-(Real.exp u0 / (Real.exp u0 - 1) ^ 2) * aLine ^ 2)
        - (((∑ l : Fin m × Fin m, (mLine l) ^ 2 * Real.exp (A l))
          * (∑ l : Fin m × Fin m, Real.exp (A l))
          - (∑ l : Fin m × Fin m, mLine l * Real.exp (A l)) ^ 2)
        / (∑ l : Fin m × Fin m, Real.exp (A l)) ^ 2) := by
    have hA : deriv (fun t => deriv f t) 0
        = deriv (fun t => deriv g1 t - deriv g2 t) 0 := by
      rw [hder_f.deriv_eq]
    rw [hA]
    exact hgg.deriv
  change hessianQuad G η σ v = _
  rw [hHQ, hsecond]



theorem reactant_u_update {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) (x : ℝ) :
    p.u η (Function.update σ k x) = p.u η σ + (x - σ k) * p.N k := by
  unfold ReactantCycleParams.u
  have hsum : (∑ r, p.N r * (Function.update σ k x) r)
      = (∑ r, p.N r * σ r) + (x - σ k) * p.N k := by
    have hL := Finset.add_sum_erase Finset.univ
      (fun r => p.N r * (Function.update σ k x) r) (Finset.mem_univ k)
    have hR := Finset.add_sum_erase Finset.univ
      (fun r => p.N r * σ r) (Finset.mem_univ k)
    rw [← hL, ← hR]
    have herase : ∑ r ∈ Finset.univ.erase k, p.N r * (Function.update σ k x) r
        = ∑ r ∈ Finset.univ.erase k, p.N r * σ r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      simp [Function.update, hrk]
    rw [herase, Function.update_self]
    ring
  rw [hsum]
  ring

theorem reactant_denom_update {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
    (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) (x : ℝ) :
    p.denom η (Function.update σ k x)
      = ∑ l : Fin m × Fin m, Real.exp (
          (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
              - ∑ r, p.slopeY l.1 l.2 r * σ r)
            - (x - σ k) * p.slopeY l.1 l.2 k) := by
  unfold ReactantCycleParams.denom ReactantCycleParams.termExp
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hsum : (∑ r, p.slopeY i j r * (Function.update σ k x) r)
      = (∑ r, p.slopeY i j r * σ r) + (x - σ k) * p.slopeY i j k := by
    have hL := Finset.add_sum_erase Finset.univ
      (fun r => p.slopeY i j r * (Function.update σ k x) r) (Finset.mem_univ k)
    have hR := Finset.add_sum_erase Finset.univ
      (fun r => p.slopeY i j r * σ r) (Finset.mem_univ k)
    rw [← hL, ← hR]
    have herase : ∑ r ∈ Finset.univ.erase k,
        p.slopeY i j r * (Function.update σ k x) r
        = ∑ r ∈ Finset.univ.erase k, p.slopeY i j r * σ r := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      simp [Function.update, hrk]
    rw [herase, Function.update_self]
    ring
  rw [hsum]
  ring

/- Explicit Gibbs formula for the reaction-order partial derivative
`∂G/∂σ_k` of the unicyclic logarithmic kernel. -/
set_option maxHeartbeats 800000 in
theorem partialSigma_logFluxKernel
    {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ) (k : Fin q) :
    partialSigma p.logFluxKernel η σ k =
      p.N k / (Real.exp (p.u η σ) - 1)
        + (∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k
            * Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
              - ∑ r, p.slopeY l.1 l.2 r * σ r))
          / (∑ l : Fin m × Fin m,
              Real.exp (p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
                - ∑ r, p.slopeY l.1 l.2 r * σ r)) := by
  unfold partialSigma
  set U0 : ℝ := p.u η σ with hU0
  have hu0 : 0 < U0 := by simpa [U0] using hu
  let u : ℝ := U0 - σ k * p.N k
  let a : ℝ := p.N k
  have hnum : HasDerivAt
      (fun x => Real.log (1 - Real.exp (-(p.u η (Function.update σ k x)))))
      (p.N k / (Real.exp U0 - 1)) (σ k) := by
    have hargpos : 0 < u + σ k * a := by dsimp [u, a, U0]; ring_nf; exact hu
    have h := hasDerivAt_log_one_sub_exp_neg_affine (u := u) (a := a) (t := σ k) hargpos
    have harg : u + σ k * a = U0 := by dsimp [u, a]; ring
    have h' : HasDerivAt (fun s => Real.log (1 - Real.exp (-(u + s * a))))
        (p.N k / (Real.exp U0 - 1)) (σ k) := by
      refine h.congr_deriv ?_
      dsimp [a]
      rw [harg]
    have hfun : (fun x => Real.log (1 - Real.exp (-(p.u η (Function.update σ k x)))))
        = fun s => Real.log (1 - Real.exp (-(u + s * a))) := by
      funext x
      rw [reactant_u_update p η σ k x]
      have harg' : p.u η σ + (x - σ k) * p.N k = u + x * a := by
        dsimp [u, a, U0]; ring
      rw [harg']
    rw [hfun]
    exact h'
  let A : Fin m × Fin m → ℝ := fun l =>
    p.logTerm0 l.1 l.2 - p.slopeX l.1 l.2 * p.f * η
      - ∑ r, p.slopeY l.1 l.2 r * σ r
  let mfun : Fin m × Fin m → ℝ := fun l => p.slopeY l.1 l.2 k
  let A' : Fin m × Fin m → ℝ := fun l => A l + σ k * mfun l
  have hden : HasDerivAt (fun x => Real.log (p.denom η (Function.update σ k x)))
      (-((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
          / (∑ l : Fin m × Fin m, Real.exp (A l)))) (σ k) := by
    have h := hasDerivAt_log_sum_exp_affine (A := A') (m := mfun) (t := σ k)
    have hval : ∀ l, A' l - σ k * mfun l = A l := by
      intro l; dsimp [A', mfun]; ring
    have hden_eq : (fun x => p.denom η (Function.update σ k x))
        = fun s => ∑ l : Fin m × Fin m, Real.exp (A' l - s * mfun l) := by
      funext x
      rw [reactant_denom_update p η σ k x]
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      dsimp [A', A, mfun]
      ring
    have hfun2 : (fun x => Real.log (p.denom η (Function.update σ k x)))
        = fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (A' l - s * mfun l)) := by
      funext x
      rw [congrFun hden_eq x]
    have hderiv : (∑ l : Fin m × Fin m, -(mfun l) * Real.exp (A' l - σ k * mfun l))
        / (∑ l : Fin m × Fin m, Real.exp (A' l - σ k * mfun l))
        = -((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
            / (∑ l : Fin m × Fin m, Real.exp (A l))) := by
      have hnum' : (∑ l : Fin m × Fin m, -(mfun l) * Real.exp (A' l - σ k * mfun l))
          = -(∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [hval l]
        dsimp [mfun]
        ring
      have hden' : (∑ l : Fin m × Fin m, Real.exp (A' l - σ k * mfun l))
          = ∑ l : Fin m × Fin m, Real.exp (A l) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hval l]
      rw [hnum', hden']
      rw [neg_div]
    have h' : HasDerivAt (fun s => Real.log (∑ l : Fin m × Fin m, Real.exp (A' l - s * mfun l)))
        (-((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
            / (∑ l : Fin m × Fin m, Real.exp (A l)))) (σ k) :=
      h.congr_deriv hderiv
    rw [hfun2]
    exact h'
  have hu_eventually : ∀ᶠ x in 𝓝 (σ k), 0 < p.u η (Function.update σ k x) := by
    have hcont : Continuous fun x : ℝ => p.u η (Function.update σ k x) := by
      have hfun : (fun x : ℝ => p.u η (Function.update σ k x))
          = fun x => p.u η σ + (x - σ k) * p.N k := by
        funext x; exact reactant_u_update p η σ k x
      rw [hfun]
      fun_prop
    have h0 : 0 < p.u η (Function.update σ k (σ k)) := by
      simpa [Function.update_eq_self] using hu
    exact hcont.continuousAt.eventually_mem (Ioi_mem_nhds h0)
  have heq : (fun x => p.logFluxKernel η (Function.update σ k x))
      =ᶠ[𝓝 (σ k)]
      fun x => Real.log (1 - Real.exp (-(p.u η (Function.update σ k x))))
        - Real.log (p.denom η (Function.update σ k x)) := by
    filter_upwards [hu_eventually] with x hx
    have hnum_pos : 0 < 1 - Real.exp (-(p.u η (Function.update σ k x))) := by
      have hlt : Real.exp (-(p.u η (Function.update σ k x))) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      linarith
    unfold ReactantCycleParams.logFluxKernel ReactantCycleParams.fluxAt
    exact Real.log_div hnum_pos.ne' (p.denom_pos _ _).ne'
  have hsub := hnum.sub hden
  have hres : HasDerivAt (fun x => p.logFluxKernel η (Function.update σ k x))
      (p.N k / (Real.exp U0 - 1)
        - (-((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
            / (∑ l : Fin m × Fin m, Real.exp (A l))))) (σ k) :=
    hsub.congr_of_eventuallyEq heq
  rw [hres.deriv]
  have hU0' : U0 = p.u η σ := hU0
  rw [hU0']
  change p.N k / (Real.exp (p.u η σ) - 1)
      - (-((∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
          / (∑ l : Fin m × Fin m, Real.exp (A l))))
    = p.N k / (Real.exp (p.u η σ) - 1)
      + (∑ l : Fin m × Fin m, p.slopeY l.1 l.2 k * Real.exp (A l))
        / (∑ l : Fin m × Fin m, Real.exp (A l))
  ring



end
end FormalChemResearch.ElectrocatalysisLimits
