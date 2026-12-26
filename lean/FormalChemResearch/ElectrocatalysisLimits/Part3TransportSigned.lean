module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: signed boundary layers and product accumulation curvature.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TransportBoundary3

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Filter
open scoped BigOperators Topology
open Chemlib.Electrochemistry.TafelIdentifiability.Foundations

noncomputable section

/-! ## Signed boundary layers: product accumulation -/

/-- Signed boundary-layer log-concentration.  `ε k = -1` gives a consumed
reactant `σ_k = σ_{b,k} + log(1 - x/j_{L,k})`; `ε k = 1` gives an accumulated
product `σ_k = σ_{b,k} + log(1 + x/j_{L,k})`. -/
def logBoundarySigned {q : ℕ} (σb jL ε : Fin q → ℝ) (x : ℝ) : Fin q → ℝ :=
  fun k => σb k + Real.log (1 + ε k * (x / jL k))

/-- Signed boundary-layer slope `v_k = ε_k s_k / (1 + ε_k s_k)`, so that
`d/dη logBoundarySigned_k = g v_k`. -/
def boundarySlopeSigned {q : ℕ} (jL ε : Fin q → ℝ) (x : ℝ) : Fin q → ℝ :=
  fun k => ε k * (x / jL k) / (1 + ε k * (x / jL k))

/-- Signed coupled direction `(1, g v)` in the `(η, σ)` Hessian coordinates. -/
def signedCoupledDir {q : ℕ} (g : ℝ) (v : Fin q → ℝ) : Fin (q + 1) → ℝ :=
  fun i => Fin.cases (1 : ℝ) (fun k => g * v k) i

theorem hasDerivAt_logBoundarySigned_comp {q : ℕ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {j' η : ℝ} (hjL : ∀ k, 0 < jL k) (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k)) (hj : HasDerivAt j j' η) (k : Fin q) :
    HasDerivAt (fun t => logBoundarySigned σb jL ε (j t) k)
      ((j' / j η) * boundarySlopeSigned jL ε (j η) k) η := by
  let sfun : ℝ → ℝ := fun t => j t / jL k
  have hs : HasDerivAt sfun (j' / jL k) η := hj.div_const (jL k)
  have harg : HasDerivAt (fun t => 1 + ε k * sfun t) (ε k * (j' / jL k)) η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).add (hs.const_mul (ε k))
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + fun t => ε k * sfun t)
        = fun t => 1 + ε k * sfun t := by funext t; rfl
    rw [hfun] at h
    simpa [mul_comm] using h
  have hargpos : 0 < 1 + ε k * sfun η := hdom k
  have hlog := harg.log hargpos.ne'
  have hconst : HasDerivAt (fun _ : ℝ => σb k) 0 η := hasDerivAt_const η (σb k)
  have hadd := hconst.add hlog
  have hfun : (fun t => logBoundarySigned σb jL ε (j t) k)
      = fun t => σb k + Real.log (1 + ε k * sfun t) := by
    funext t; simp [logBoundarySigned, sfun]
  rw [hfun]
  have hval : (0 : ℝ) + (ε k * (j' / jL k)) / (1 + ε k * sfun η)
      = (j' / j η) * boundarySlopeSigned jL ε (j η) k := by
    dsimp [sfun, boundarySlopeSigned]
    field_simp [(hjL k).ne', hjpos.ne', hargpos.ne']
    ring
  exact hadd.congr_deriv hval

theorem hasDerivAt_boundarySlopeSigned_comp {q : ℕ} {jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {j' η : ℝ} (hjL : ∀ k, 0 < jL k) (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k)) (hj : HasDerivAt j j' η) (k : Fin q) :
    HasDerivAt (fun t => boundarySlopeSigned jL ε (j t) k)
      ((j' / j η) * boundarySlopeSigned jL ε (j η) k
        * (1 - boundarySlopeSigned jL ε (j η) k)) η := by
  let sfun : ℝ → ℝ := fun t => j t / jL k
  have hs : HasDerivAt sfun (j' / jL k) η := hj.div_const (jL k)
  have hnum : HasDerivAt (fun t => ε k * sfun t) (ε k * (j' / jL k)) η :=
    hs.const_mul (ε k)
  have hden : HasDerivAt (fun t => 1 + ε k * sfun t) (ε k * (j' / jL k)) η := by
    have h := (hasDerivAt_const (x := η) (1 : ℝ)).add (hs.const_mul (ε k))
    have hfun : ((fun _ : ℝ => (1 : ℝ)) + fun t => ε k * sfun t)
        = fun t => 1 + ε k * sfun t := by funext t; rfl
    rw [hfun] at h
    simpa [mul_comm] using h
  have hargpos : 0 < 1 + ε k * sfun η := hdom k
  have hdiv := hnum.div hden hargpos.ne'
  have hfun : (fun t => boundarySlopeSigned jL ε (j t) k)
      = fun t => (ε k * sfun t) / (1 + ε k * sfun t) := by
    funext t; simp [boundarySlopeSigned, sfun]
  rw [hfun]
  convert hdiv using 1
  have hne2 : 1 + ε k * (j η / jL k) ≠ 0 := hargpos.ne'
  have hne2' : ε k * j η + jL k ≠ 0 := by
    intro hzero
    apply hne2
    have hjLne : jL k ≠ 0 := (hjL k).ne'
    field_simp [hjLne]
    linarith
  dsimp [sfun, boundarySlopeSigned]
  field_simp [(hjL k).ne', hjpos.ne', hne2, hne2']
  have hne2'' : jL k + ε k * j η ≠ 0 := by simpa [add_comm] using hne2'
  field_simp [hne2'']

theorem deriv_logBoundarySigned_eventually_eq {q : ℕ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {j' η : ℝ} (hjL : ∀ k, 0 < jL k) (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k)) (hj : HasDerivAt j j' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) (k : Fin q) :
    (fun t => deriv (fun s => logBoundarySigned σb jL ε (j s) k) t)
      =ᶠ[𝓝 η] fun t => (deriv j t / j t) * boundarySlopeSigned jL ε (j t) k := by
  have hjcont : ContinuousAt j η := hj.continuousAt
  have hjpos_ev : ∀ᶠ t in 𝓝 η, 0 < j t := hjcont.eventually (lt_mem_nhds hjpos)
  have hdom_ev : ∀ᶠ t in 𝓝 η, ∀ k', 0 < 1 + ε k' * (j t / jL k') := by
    rw [Filter.eventually_all]
    intro k'
    have hcont : ContinuousAt (fun t : ℝ => 1 + ε k' * (j t / jL k')) η := by
      have h : ContinuousAt (fun t : ℝ => j t / jL k') η := hjcont.div_const (jL k')
      exact continuousAt_const.add (h.const_mul (ε k'))
    exact hcont.eventually (lt_mem_nhds (hdom k'))
  filter_upwards [hjpos_ev, hdom_ev, hjdiff] with t hjpt hdom_t htdiff
  exact (hasDerivAt_logBoundarySigned_comp hjL hjpt hdom_t htdiff.hasDerivAt k).deriv

theorem hasDerivAt_deriv_logBoundarySigned_comp {q : ℕ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {j' j'' η : ℝ} (hjL : ∀ k, 0 < jL k) (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k)) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) (k : Fin q) :
    HasDerivAt (fun t => deriv (fun s => logBoundarySigned σb jL ε (j s) k) t)
      ((j'' / j η - (j' / j η) ^ 2) * boundarySlopeSigned jL ε (j η) k
        + (j' / j η) ^ 2 * boundarySlopeSigned jL ε (j η) k
          * (1 - boundarySlopeSigned jL ε (j η) k)) η := by
  have hg := hasDerivAt_gfun hjpos hj hj2
  have hv := hasDerivAt_boundarySlopeSigned_comp hjL hjpos hdom hj k
  have hprod := hg.mul hv
  have hval : (j'' / j η - (j' / j η) ^ 2) * boundarySlopeSigned jL ε (j η) k
      + (deriv j η / j η) * ((j' / j η) * boundarySlopeSigned jL ε (j η) k
        * (1 - boundarySlopeSigned jL ε (j η) k))
      = (j'' / j η - (j' / j η) ^ 2) * boundarySlopeSigned jL ε (j η) k
        + (j' / j η) ^ 2 * boundarySlopeSigned jL ε (j η) k
          * (1 - boundarySlopeSigned jL ε (j η) k) := by
    rw [hj.deriv]; ring
  have hprod' := hprod.congr_deriv hval
  exact hprod'.congr_of_eventuallyEq
    (deriv_logBoundarySigned_eventually_eq hjL hjpos hdom hj hjdiff k)

theorem coupled_curvature_identity_signed
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {b v : Fin q → ℝ} {g g' : ℝ}
    (_hu : 0 < u)
    (_hjL : ∀ k, 0 < jL k)
    (_hjpos : 0 < j η)
    (_hdom : ∀ k, 0 < 1 + ε k * (j η / jL k))
    (hbv : ∀ k, b k * v k ≤ 0)
    (_hvlt : ∀ k, v k < 1)
    (hcouple : ∀ᶠ t in 𝓝 η,
      Real.log (j t) = G t (logBoundarySigned σb jL ε (j t)))
    (_hb_def : ∀ k, b k = partialSigma G η (logBoundarySigned σb jL ε (j η)) k)
    (_hv_def : ∀ k, v k = boundarySlopeSigned jL ε (j η) k)
    (_hH : ∀ w : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundarySigned σb jL ε (j η)) w ≤ 0)
    (_hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundarySigned σb jL ε (j s))) t)
        (hessianQuad G η (logBoundarySigned σb jL ε (j η)) (signedCoupledDir g v)
          + ∑ k, b k * (g' * v k + g ^ 2 * v k * (1 - v k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η
      = (hessianQuad G η (logBoundarySigned σb jL ε (j η)) (signedCoupledDir g v)
          + g ^ 2 * ∑ k, b k * v k * (1 - v k))
        / (1 - ∑ k, b k * v k) := by
  let σ : Fin q → ℝ := logBoundarySigned σb jL ε (j η)
  let H : ℝ := hessianQuad G η σ (signedCoupledDir g v)
  let S : ℝ := ∑ k, b k * v k
  let W : ℝ := ∑ k, b k * v k * (1 - v k)
  let X : ℝ := deriv (fun t => deriv (fun s => Real.log (j s)) t) η
  let F : ℝ → ℝ := fun t => G t (logBoundarySigned σb jL ε (j t))
  let L : ℝ → ℝ := fun t => Real.log (j t)
  let V : ℝ := H + ∑ k, b k * (g' * v k + g ^ 2 * v k * (1 - v k))
  have hEqFL : L =ᶠ[𝓝 η] F := hcouple
  have hderder : deriv (deriv L) η = deriv (deriv F) η := hEqFL.deriv.deriv_eq
  have hF2V : HasDerivAt (deriv F) V η := by
    simpa [F, V, H, σ] using hF2
  have hXeqV : X = V := by
    dsimp [X, L]
    rw [hderder, hF2V.deriv]
  have hsumV : (∑ k, b k * (g' * v k + g ^ 2 * v k * (1 - v k)))
      = g' * S + g ^ 2 * W := by
    have hterm : ∀ k, b k * (g' * v k + g ^ 2 * v k * (1 - v k))
        = g' * (b k * v k) + g ^ 2 * (b k * v k * (1 - v k)) := by
      intro k; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hXeq : X = H + g' * S + g ^ 2 * W := by
    rw [hXeqV]
    dsimp [V]
    rw [hsumV]
    ring
  have hg'X : g' = X := hg'
  have hXlin : X = H + X * S + g ^ 2 * W := by
    calc X = H + g' * S + g ^ 2 * W := hXeq
      _ = H + X * S + g ^ 2 * W := by rw [hg'X]
  have hS_nonpos : S ≤ 0 := Finset.sum_nonpos fun k _ => hbv k
  have hDpos : 0 < 1 - S := by linarith
  have hXD : X * (1 - S) = H + g ^ 2 * W := by nlinarith [hXlin]
  have hXD' : X = (H + g ^ 2 * W) / (1 - S) := by
    rw [eq_div_iff hDpos.ne']
    exact hXD
  simpa [X, H, W, S, σ] using hXD'

theorem coupled_curvature_nonpos_signed
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {b v : Fin q → ℝ} {g g' : ℝ}
    (hu : 0 < u)
    (hjL : ∀ k, 0 < jL k)
    (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k))
    (hbv : ∀ k, b k * v k ≤ 0)
    (hvlt : ∀ k, v k < 1)
    (hcouple : ∀ᶠ t in 𝓝 η,
      Real.log (j t) = G t (logBoundarySigned σb jL ε (j t)))
    (hb_def : ∀ k, b k = partialSigma G η (logBoundarySigned σb jL ε (j η)) k)
    (hv_def : ∀ k, v k = boundarySlopeSigned jL ε (j η) k)
    (hH : ∀ w : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundarySigned σb jL ε (j η)) w ≤ 0)
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundarySigned σb jL ε (j s))) t)
        (hessianQuad G η (logBoundarySigned σb jL ε (j η)) (signedCoupledDir g v)
          + ∑ k, b k * (g' * v k + g ^ 2 * v k * (1 - v k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  rw [coupled_curvature_identity_signed hu hjL hjpos hdom hbv hvlt hcouple hb_def hv_def
    hH hg hg' hF2]
  have hS_nonpos : (∑ k, b k * v k) ≤ 0 := Finset.sum_nonpos fun k _ => hbv k
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  have hHv : hessianQuad G η (logBoundarySigned σb jL ε (j η))
      (signedCoupledDir g v) ≤ 0 := hH _
  have hW_nonpos : (∑ k, b k * v k * (1 - v k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k _
    have h1 : b k * v k ≤ 0 := hbv k
    have h2 : 0 ≤ 1 - v k := by linarith [hvlt k]
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have hprod : g ^ 2 * ∑ k, b k * v k * (1 - v k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hg2 hW_nonpos
  linarith

theorem boundarySlopeSigned_bounds {q : ℕ} {jL ε : Fin q → ℝ} {x : ℝ}
    (hjL : ∀ k, 0 < jL k) (hx : 0 < x)
    (hdom : ∀ k, 0 < 1 + ε k * (x / jL k))
    (_hε : ∀ k, ε k = 1 ∨ ε k = -1) (k : Fin q) :
    (ε k = 1 → 0 < boundarySlopeSigned jL ε x k ∧ boundarySlopeSigned jL ε x k < 1) ∧
    (ε k = -1 → boundarySlopeSigned jL ε x k < 0) := by
  constructor
  · intro hk
    have hs : 0 < x / jL k := div_pos hx (hjL k)
    have hden : 0 < 1 + ε k * (x / jL k) := hdom k
    constructor
    · have hv : boundarySlopeSigned jL ε x k = (x / jL k) / (1 + x / jL k) := by
        simp [boundarySlopeSigned, hk]
      rw [hv]
      exact div_pos hs (by simpa [hk] using hden)
    · have hv : boundarySlopeSigned jL ε x k = (x / jL k) / (1 + x / jL k) := by
        simp [boundarySlopeSigned, hk]
      rw [hv]
      rw [div_lt_one (by simpa [hk] using hden)]
      linarith
  · intro hk
    have hs : 0 < x / jL k := div_pos hx (hjL k)
    have hden : 0 < 1 - x / jL k := by simpa [hk] using hdom k
    have hv : boundarySlopeSigned jL ε x k = -(x / jL k) / (1 - x / jL k) := by
      simp [boundarySlopeSigned, hk, sub_eq_add_neg]
    rw [hv]
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- Abstract signed boundary-layer curvature nonpositivity (including product
accumulation): for any abstract `LogFluxKernel` satisfying joint concavity `hH`
and the explicit chain-rule hypothesis `hF2`, if coordinates with `ε_k = -1` are
consumed reactants (`b_k ≥ 0`) and coordinates with `ε_k = 1` are accumulated
products (`b_k ≤ 0`), then `b_k v_k ≤ 0` for every species and the coupled
logarithmic curvature remains nonpositive.  Note: concrete `ReactantCycleParams`
has nonnegative forward stoichiometry (`b_k ≥ 0` on all coordinates), so
non-trivial `b_k < 0` product instantiation requires a product-inhibited
`LogFluxKernel` outside `ReactantCycleParams`. -/
theorem product_accumulation_curvature_nonpos
    {q : ℕ} {G : LogFluxKernel q} {u η : ℝ} {σb jL ε : Fin q → ℝ}
    {j : ℝ → ℝ} {b : Fin q → ℝ} {g g' : ℝ}
    (hu : 0 < u)
    (hjL : ∀ k, 0 < jL k)
    (hjpos : 0 < j η)
    (hdom : ∀ k, 0 < 1 + ε k * (j η / jL k))
    (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (hsign : ∀ k, (ε k = -1 → 0 ≤ b k) ∧ (ε k = 1 → b k ≤ 0))
    (hcouple : ∀ᶠ t in 𝓝 η,
      Real.log (j t) = G t (logBoundarySigned σb jL ε (j t)))
    (hb_def : ∀ k, b k = partialSigma G η (logBoundarySigned σb jL ε (j η)) k)
    (hH : ∀ w : Fin (q + 1) → ℝ,
        hessianQuad G η (logBoundarySigned σb jL ε (j η)) w ≤ 0)
    (hg : g = deriv (fun t => Real.log (j t)) η)
    (hg' : g' = deriv (fun t => deriv (fun s => Real.log (j s)) t) η)
    (hF2 : HasDerivAt
        (fun t => deriv (fun s => G s (logBoundarySigned σb jL ε (j s))) t)
        (hessianQuad G η (logBoundarySigned σb jL ε (j η))
            (signedCoupledDir g (boundarySlopeSigned jL ε (j η)))
          + ∑ k, b k * (g' * boundarySlopeSigned jL ε (j η) k
              + g ^ 2 * boundarySlopeSigned jL ε (j η) k
                * (1 - boundarySlopeSigned jL ε (j η) k))) η) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  have hbv : ∀ k, b k * boundarySlopeSigned jL ε (j η) k ≤ 0 := by
    intro k
    rcases hε k with hk | hk
    · have hb : b k ≤ 0 := (hsign k).2 hk
      have hvpos : 0 < boundarySlopeSigned jL ε (j η) k :=
        ((boundarySlopeSigned_bounds hjL hjpos hdom hε k).1 hk).1
      exact mul_nonpos_of_nonpos_of_nonneg hb hvpos.le
    · have hb : 0 ≤ b k := (hsign k).1 hk
      have hvneg : boundarySlopeSigned jL ε (j η) k < 0 :=
        ((boundarySlopeSigned_bounds hjL hjpos hdom hε k).2 hk)
      exact mul_nonpos_of_nonneg_of_nonpos hb hvneg.le
  have hvlt : ∀ k, boundarySlopeSigned jL ε (j η) k < 1 := by
    intro k
    rcases hε k with hk | hk
    · exact ((boundarySlopeSigned_bounds hjL hjpos hdom hε k).1 hk).2
    · have hvneg : boundarySlopeSigned jL ε (j η) k < 0 :=
        ((boundarySlopeSigned_bounds hjL hjpos hdom hε k).2 hk)
      linarith
  exact coupled_curvature_nonpos_signed hu hjL hjpos hdom hbv hvlt hcouple hb_def
    (fun k => rfl) hH hg hg' hF2


end
end FormalChemResearch.ElectrocatalysisLimits
