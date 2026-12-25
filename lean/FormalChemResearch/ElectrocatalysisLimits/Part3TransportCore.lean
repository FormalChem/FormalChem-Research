/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: Koutecky-Levich and constant-reaction-order transport curvature bounds.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3Defs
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

/-! ## Koutecký–Levich (A1) -/

/-- The Koutecký–Levich current `j = j_k j_L / (j_k + j_L)`. -/
def klCurrent (jk : ℝ → ℝ) (jL : ℝ) : ℝ → ℝ :=
  fun t => kouteckyLevichCurrent jk jL t

theorem apparentAlpha_kl_curvature
    {f jk' jL η αk' : ℝ} {jk : ℝ → ℝ} (hf : 0 < f) (hjL : 0 < jL)
    (hjk : HasDerivAt jk jk' η) (hjkpos : 0 < jk η)
    (hjk_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ jk t)
    (hαk : HasDerivAt (fun t => apparentAlpha f jk t) αk' η) :
    let s := kouteckyLevichCurrent jk jL η / jL
    deriv (fun t => apparentAlpha f (kouteckyLevichCurrent jk jL) t) η
      = (1 - s) * (αk' - f * s * (apparentAlpha f jk η) ^ 2) := by
  intro s
  have hcont : ∀ᶠ t in 𝓝 η, 0 < jk t :=
    hjk.continuousAt.eventually (lt_mem_nhds hjkpos)
  have heq : (fun t => apparentAlpha f (kouteckyLevichCurrent jk jL) t)
      =ᶠ[𝓝 η] fun t => (1 - kouteckyLevichCurrent jk jL t / jL) * apparentAlpha f jk t := by
    filter_upwards [hjk_loc, hcont] with t ht hpos
    exact apparentAlpha_kouteckyLevich ht.hasDerivAt hpos hjL
  have hden : jk η + jL ≠ 0 := (add_pos hjkpos hjL).ne'
  have hfun : (fun t => kouteckyLevichCurrent jk jL t / jL)
      = fun t => jk t / (jk t + jL) := by
    funext t
    simp only [kouteckyLevichCurrent]
    field_simp [hjL.ne']
  have hraw := hjk.div (hjk.add_const jL) hden
  have hs_deriv : HasDerivAt (fun t => kouteckyLevichCurrent jk jL t / jL)
      (jk' * jL / (jk η + jL) ^ 2) η := by
    rw [hfun]
    apply hraw.congr_deriv
    field_simp [hden]
    ring
  have hs_eq : jk' * jL / (jk η + jL) ^ 2
      = f * s * (1 - s) * apparentAlpha f jk η := by
    have hs : s = jk η / (jk η + jL) := by
      simp only [s, kouteckyLevichCurrent]
      field_simp [hjL.ne', hden]
    rw [hs, apparentAlpha, hjk.deriv]
    field_simp [hden, hjkpos.ne', hjL.ne', hf.ne']
    ring
  have hs1 : HasDerivAt (fun t => 1 - kouteckyLevichCurrent jk jL t / jL)
      (-(f * s * (1 - s) * apparentAlpha f jk η)) η := by
    have hc : HasDerivAt (fun t => (1 : ℝ) - kouteckyLevichCurrent jk jL t / jL)
        (-(f * s * (1 - s) * apparentAlpha f jk η)) η := by
      have hc0 := (hasDerivAt_const (x := η) (1 : ℝ)).sub hs_deriv
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun t => kouteckyLevichCurrent jk jL t / jL)
          = fun t => 1 - kouteckyLevichCurrent jk jL t / jL := by
        funext t; rfl
      rw [hfun] at hc0
      simpa [hs_eq] using hc0
    exact hc
  have hprod := hs1.mul hαk
  have hderiv : deriv (fun t => apparentAlpha f (kouteckyLevichCurrent jk jL) t) η
      = -(f * s * (1 - s) * apparentAlpha f jk η) * apparentAlpha f jk η
        + (1 - s) * αk' := by
    rw [heq.deriv_eq]
    exact hprod.deriv
  rw [hderiv]
  ring

theorem kl_curvature_nonpos
    {f jk' jL η αk' : ℝ} {jk : ℝ → ℝ} (hf : 0 < f) (hjL : 0 < jL)
    (hjk : HasDerivAt jk jk' η) (hjkpos : 0 < jk η)
    (hjk_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ jk t)
    (hαk : HasDerivAt (fun t => apparentAlpha f jk t) αk' η)
    (hαk' : αk' ≤ 0) :
    deriv (fun t => apparentAlpha f (kouteckyLevichCurrent jk jL) t) η ≤ 0 := by
  rw [apparentAlpha_kl_curvature hf hjL hjk hjkpos hjk_loc hαk]
  set s := kouteckyLevichCurrent jk jL η / jL
  have hsum : 0 < jk η + jL := add_pos hjkpos hjL
  have hs : s = jk η / (jk η + jL) := by
    simp only [s, kouteckyLevichCurrent]
    field_simp [hjL.ne', hsum.ne']
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact div_nonneg (le_of_lt hjkpos) hsum.le
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hsum]
    linarith
  have hbracket : αk' - f * s * (apparentAlpha f jk η) ^ 2 ≤ 0 := by
    have hfs : 0 ≤ f * s * (apparentAlpha f jk η) ^ 2 := by positivity
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hbracket

/-! ## General constant reaction order `p > 0` (A2) -/

/-- Reduction factor `h_p(s) = (1-s)/(1-s+p*s)` for reaction order `p`. -/
def constOrderFactor (p s : ℝ) : ℝ := (1 - s) / (1 - s + p * s)

theorem constOrderFactor_denom_pos {p s : ℝ} (hp : 0 < p) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 - s + p * s := by
  nlinarith [mul_nonneg hp.le hs0]

theorem constOrderFactor_pos {p s : ℝ} (hp : 0 < p) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < constOrderFactor p s := by
  unfold constOrderFactor
  have hden := constOrderFactor_denom_pos hp hs0 hs1
  exact div_pos (by linarith) hden

theorem hasDerivAt_constOrderFactor {p s : ℝ} (hp : 0 < p) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (constOrderFactor p) (-p / (1 - s + p * s) ^ 2) s := by
  unfold constOrderFactor
  have hden : 1 - s + p * s ≠ 0 := (constOrderFactor_denom_pos hp hs0 hs1).ne'
  have hnum : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    have h := (hasDerivAt_const (x := s) (1 : ℝ)).sub (hasDerivAt_id s)
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => 1 - x := by
      funext x; rfl
    rw [hfun] at h
    simpa using h
  have hdenh : HasDerivAt (fun x : ℝ => 1 - x + p * x) (-1 + p) s := by
    have h0 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := hnum
    have h1 : HasDerivAt (fun x : ℝ => p * x) p s := by
      have := (hasDerivAt_id s).const_mul p
      simpa [mul_comm] using this
    have h := h0.add h1
    have hfun : ((fun x : ℝ => 1 - x) + fun x : ℝ => p * x)
        = fun x : ℝ => 1 - x + p * x := by
      funext x; rfl
    rw [hfun] at h
    simpa using h
  have h := hnum.div hdenh hden
  apply h.congr_deriv
  field_simp [hden]
  ring

/-- Local first-derivative relation implied by `j = j_k (1 - j / j_L)^p`. -/
theorem constOrder_deriv_relation
    {p jL η : ℝ} {j jk : ℝ → ℝ} (hjL : 0 < jL) (hp : 0 < p)
    (hjpos : 0 < j η) (hlt : j η < jL) (hjkpos : 0 < jk η)
    (himpl : ∀ t, j t = jk t * (1 - j t / jL) ^ p)
    (hj_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t)
    (hjk_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ jk t) :
    ∀ᶠ t in 𝓝 η,
      deriv (fun s => Real.log (j s)) t
        = constOrderFactor p (j t / jL) * deriv (fun s => Real.log (jk s)) t := by
  have hjη : DifferentiableAt ℝ j η := hj_loc.self_of_nhds
  have hjkη : DifferentiableAt ℝ jk η := hjk_loc.self_of_nhds
  have hj_ev : ∀ᶠ t in 𝓝 η, 0 < j t :=
    hjη.continuousAt.eventually_mem (Ioi_mem_nhds hjpos)
  have hlt_ev : ∀ᶠ t in 𝓝 η, j t < jL :=
    hjη.continuousAt.eventually_mem (Iio_mem_nhds hlt)
  have hjk_ev : ∀ᶠ t in 𝓝 η, 0 < jk t :=
    hjkη.continuousAt.eventually_mem (Ioi_mem_nhds hjkpos)
  filter_upwards [hj_loc, hjk_loc, hj_ev, hlt_ev, hjk_ev] with t
    hjt hjk tpos tlt hjkpos'
  set s : ℝ := j t / jL with hs_def
  set l : ℝ := deriv (fun x => Real.log (j x)) t with hl_def
  set lk : ℝ := deriv (fun x => Real.log (jk x)) t with hlk_def
  have hj_t : DifferentiableAt ℝ j t := hjt
  have hjk_t : DifferentiableAt ℝ jk t := hjk
  have hjt_deriv : HasDerivAt j (deriv j t) t := hj_t.hasDerivAt
  have hjkt_deriv : HasDerivAt jk (deriv jk t) t := hjk_t.hasDerivAt
  have hlogj : HasDerivAt (fun x => Real.log (j x)) (deriv j t / j t) t :=
    hjt_deriv.log tpos.ne'
  have hlogjk : HasDerivAt (fun x => Real.log (jk x)) (deriv jk t / jk t) t :=
    hjkt_deriv.log hjkpos'.ne'
  have hs0 : 0 ≤ s := div_nonneg tpos.le hjL.le
  have hs1 : s < 1 := by
    rw [hs_def, div_lt_one (by positivity)]
    linarith
  have hzpos : 0 < 1 - s := by linarith
  have harg : HasDerivAt (fun x => 1 - j x / jL) (-(deriv j t) / jL) t := by
    have h := ((hasDerivAt_const (x := t) (1 : ℝ)).sub (hjt_deriv.div_const jL))
    have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun x => j x / jL)
        = fun x => 1 - j x / jL := by
      funext x; rfl
    rw [hfun] at h
    simpa [neg_div] using h
  have harg_eq : 1 - j t / jL = 1 - s := rfl
  have hlogarg : HasDerivAt (fun x => Real.log (1 - j x / jL))
      ((-(deriv j t) / jL) / (1 - s)) t := by
    have := harg.log (by rw [harg_eq]; exact hzpos.ne')
    simpa [harg_eq] using this
  -- Log of the model relation near `t` using positivity.
  have hpos_ev : ∀ᶠ x in 𝓝 t, 0 < j x ∧ j x < jL := by
    have h1 := hj_t.continuousAt.eventually_mem (Ioi_mem_nhds tpos)
    have h2 := hj_t.continuousAt.eventually_mem (Iio_mem_nhds tlt)
    exact h1.and h2
  have heq_log : (fun x => Real.log (j x)) =ᶠ[𝓝 t]
      fun x => Real.log (jk x) + p * Real.log (1 - j x / jL) := by
    filter_upwards [hpos_ev] with x hx
    have hxpos : 0 < j x := hx.1
    have hxlt : j x < jL := hx.2
    have hzx : 0 < 1 - j x / jL := by
      have : j x / jL < 1 := (div_lt_one (by positivity)).2 hxlt
      linarith
    have hjkx : 0 < jk x := by
      have hrel := himpl x
      have hzpow : 0 < (1 - j x / jL) ^ p := Real.rpow_pos_of_pos hzx p
      -- from j = jk * z^p and j>0 conclude jk>0
      by_contra hnonpos
      push Not at hnonpos
      have hle : j x ≤ 0 := by
        rw [hrel]
        exact mul_nonpos_of_nonpos_of_nonneg hnonpos hzpow.le
      linarith
    calc
      Real.log (j x) = Real.log (jk x * (1 - j x / jL) ^ p) := congrArg Real.log (himpl x)
      _ = Real.log (jk x) + Real.log ((1 - j x / jL) ^ p) := by
        exact Real.log_mul hjkx.ne' (Real.rpow_pos_of_pos hzx p).ne'
      _ = Real.log (jk x) + p * Real.log (1 - j x / jL) := by
        rw [Real.log_rpow hzx]
  have hderiv_eq := hlogj.unique (HasDerivAt.congr_of_eventuallyEq
    (hlogjk.add (hlogarg.const_mul p)) heq_log)
  have hl_eq : l = deriv j t / j t := hlogj.deriv
  have hlk_eq : lk = deriv jk t / jk t := hlogjk.deriv
  have hcalc : l = lk + p * ((-(deriv j t) / jL) / (1 - s)) := by
    have h := hderiv_eq
    rw [← hl_eq, ← hlk_eq] at h
    simpa [neg_div] using h
  have hjderiv : deriv j t = j t * l := by
    calc deriv j t = (deriv j t / j t) * j t := by field_simp [tpos.ne']
      _ = l * j t := by rw [← hl_eq]
      _ = j t * l := by ring
  have hs_eq : j t = s * jL := by rw [hs_def]; field_simp [hjL.ne']
  rw [hjderiv, hs_eq] at hcalc
  have hcalc' : l = lk - (p * s * l) / (1 - s) := by
    have hrew : p * ((-(s * jL * l) / jL) / (1 - s)) = -(p * s * l) / (1 - s) := by
      field_simp [hjL.ne', hzpos.ne']
    have h1 := hcalc
    rw [hrew] at h1
    rw [neg_div] at h1
    simpa [sub_eq_add_neg] using h1
  have hmul : l * (1 - s + p * s) = lk * (1 - s) := by
    have h1 : l * (1 - s) = lk * (1 - s) - p * s * l := by
      calc l * (1 - s) = (lk - (p * s * l) / (1 - s)) * (1 - s) :=
          congrArg (fun x => x * (1 - s)) hcalc'
        _ = lk * (1 - s) - (p * s * l) / (1 - s) * (1 - s) := by ring
        _ = lk * (1 - s) - p * s * l := by
          rw [div_mul_cancel₀ _ hzpos.ne']
    nlinarith
  unfold constOrderFactor
  field_simp [hzpos.ne', (constOrderFactor_denom_pos hp hs0 hs1).ne']
  nlinarith [hmul]


/-- A2 curvature nonpositivity for an arbitrary constant reaction order `p > 0`:
if `j = j_k (1 - j / j_L)^p` and the kinetic log-curvature of `j_k` is nonpositive,
then the mass-transport-coupled log-curvature is nonpositive. -/
theorem const_order_transport_curvature_nonpos
    {f jL p η : ℝ} {j jk : ℝ → ℝ}
    (_hf : 0 < f) (hjL : 0 < jL) (hp : 0 < p)
    (hjpos : 0 < j η) (hlt : j η < jL) (hjkpos : 0 < jk η)
    (himpl : ∀ t, j t = jk t * (1 - j t / jL) ^ p)
    (hj_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t)
    (hjk_loc : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ jk t)
    (hjk_curv_diff : DifferentiableAt ℝ
      (fun t => deriv (fun s => Real.log (jk s)) t) η)
    (hjk_curv : deriv (fun t => deriv (fun s => Real.log (jk s)) t) η ≤ 0) :
    deriv (fun t => deriv (fun s => Real.log (j s)) t) η ≤ 0 := by
  let s : ℝ → ℝ := fun t => j t / jL
  let lj : ℝ → ℝ := fun t => deriv (fun x => Real.log (j x)) t
  let lk : ℝ → ℝ := fun t => deriv (fun x => Real.log (jk x)) t
  have hrel : lj =ᶠ[𝓝 η] fun t => constOrderFactor p (s t) * lk t :=
    constOrder_deriv_relation hjL hp hjpos hlt hjkpos himpl hj_loc hjk_loc
  have hj_eta : DifferentiableAt ℝ j η := hj_loc.self_of_nhds
  set s0 : ℝ := s η with hs0_def
  have hs0_val : s0 = j η / jL := rfl
  have hs0_nonneg : 0 ≤ s0 := by
    rw [hs0_val]; exact div_nonneg hjpos.le hjL.le
  have hs0_lt : s0 < 1 := by
    rw [hs0_val, div_lt_one (by positivity)]; exact hlt
  have hz : 0 < 1 - s0 := by linarith
  set D : ℝ := 1 - s0 + p * s0 with hD_def
  have hDpos : 0 < D := constOrderFactor_denom_pos hp hs0_nonneg hs0_lt
  have hfacpos : 0 < constOrderFactor p s0 := constOrderFactor_pos hp hs0_nonneg hs0_lt
  -- derivative of `s` at `η`
  have hs_deriv : HasDerivAt s (deriv j η / jL) η :=
    hj_eta.hasDerivAt.div_const jL
  have hlogj_eta : HasDerivAt (fun t => Real.log (j t)) (deriv j η / j η) η :=
    hj_eta.hasDerivAt.log hjpos.ne'
  have hlogj_val : deriv (fun t => Real.log (j t)) η = deriv j η / j η := hlogj_eta.deriv
  have hs_deriv_val : deriv j η / jL
      = deriv (fun t => Real.log (j t)) η * s0 := by
    rw [hlogj_val, hs0_val]
    field_simp [hjpos.ne', hjL.ne']
  have hfac_comp : HasDerivAt (fun t => constOrderFactor p (s t))
      ((-p / D ^ 2) * (deriv j η / jL)) η := by
    have h := (hasDerivAt_constOrderFactor (p := p) (s := s0) hp hs0_nonneg hs0_lt).comp
      η hs_deriv
    change HasDerivAt (fun t => constOrderFactor p (s t))
      ((-p / D ^ 2) * (deriv j η / jL)) η at h
    exact h
  have hlk_deriv : HasDerivAt lk (deriv lk η) η := hjk_curv_diff.hasDerivAt
  have hprod : HasDerivAt (fun t => constOrderFactor p (s t) * lk t)
      ((-p / D ^ 2) * (deriv j η / jL) * lk η
        + constOrderFactor p s0 * deriv lk η) η := by
    have h := hfac_comp.mul hlk_deriv
    change HasDerivAt (fun t => constOrderFactor p (s t) * lk t)
      ((-p / D ^ 2) * (deriv j η / jL) * lk η
        + constOrderFactor p (s η) * deriv lk η) η at h
    simpa [s0] using h
  have hderiv : deriv lj η
      = (-p / D ^ 2) * (deriv j η / jL) * lk η
        + constOrderFactor p s0 * deriv lk η := by
    have hEq : deriv lj η = deriv (fun t => constOrderFactor p (s t) * lk t) η := by
      exact hrel.deriv_eq
    rw [hEq]
    exact hprod.deriv
  rw [show deriv lj η = _ from hderiv]
  have hrel_eta : deriv (fun t => Real.log (j t)) η
      = constOrderFactor p s0 * deriv (fun t => Real.log (jk t)) η := by
    simpa [lj, lk, s0] using hrel.self_of_nhds
  have hlk_eq : lk η = deriv (fun t => Real.log (jk t)) η := rfl
  rw [hs_deriv_val, hrel_eta, hlk_eq]
  have hlk_curv : deriv lk η ≤ 0 := hjk_curv
  have hterm : (-p / D ^ 2) * (constOrderFactor p s0 * deriv (fun t => Real.log (jk t)) η * s0)
      * deriv (fun t => Real.log (jk t)) η
      = -(p * s0 * constOrderFactor p s0 / D ^ 2)
        * (deriv (fun t => Real.log (jk t)) η) ^ 2 := by
    ring
  rw [hterm]
  have hcoef : 0 ≤ p * s0 * constOrderFactor p s0 / D ^ 2 := by
    positivity
  have hsq : 0 ≤ (deriv (fun t => Real.log (jk t)) η) ^ 2 := sq_nonneg _
  have hfirst : -(p * s0 * constOrderFactor p s0 / D ^ 2)
      * (deriv (fun t => Real.log (jk t)) η) ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg hcoef hsq]
  have hsecond : constOrderFactor p s0 * deriv lk η ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hfacpos) hlk_curv
  linarith


end
end FormalChemResearch.ElectrocatalysisLimits
