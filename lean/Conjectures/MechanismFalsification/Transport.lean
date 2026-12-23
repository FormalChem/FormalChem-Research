import Conjectures.MechanismFalsification.Defs
import Chemlib.Electrochemistry.TafelIdentifiability.Foundations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Transport limitations and ohmic-drop curvature (Theorem A)

This module proves the curvature identities for mass-transport-limited
polarization curves and the coupled multi-reactant boundary-layer criterion.
-/

namespace Conjectures.MechanismFalsification.Transport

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
      push_neg at hnonpos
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
    (hf : 0 < f) (hjL : 0 < jL) (hp : 0 < p)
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

/-! ## Calculus helpers for the coupled unicyclic kernel (A3) -/

private theorem hasDerivAt_affine (u a t : ℝ) :
    HasDerivAt (fun s : ℝ => u + s * a) a t := by
  have h := ((hasDerivAt_id t).const_mul a).const_add u
  simpa [mul_comm, mul_one] using h

private theorem exp_neg_smul_eq {x : ℝ} :
    Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x

private theorem exp_sub_one_ne_zero {x : ℝ} (hx : 0 < x) :
    Real.exp x - 1 ≠ 0 := by
  have h : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private theorem hasDerivAt_deriv_log_one_sub_exp_neg_line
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

private theorem log_one_sub_exp_neg_line_curvature
    {u a : ℝ} (hu : 0 < u) :
    deriv (fun t => deriv (fun s => Real.log (1 - Real.exp (-(u + s * a)))) t) 0
      = -(Real.exp u / (Real.exp u - 1) ^ 2) * a ^ 2 :=
  (hasDerivAt_deriv_log_one_sub_exp_neg_line hu).deriv

private theorem hasDerivAt_deriv_log_sum_exp_line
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

private theorem log_sum_exp_line_curvature
    {ι : Type*} [Fintype ι] [Nonempty ι] (A m : ι → ℝ) :
    deriv (fun t => deriv (fun s => Real.log (∑ l, Real.exp (A l - s * m l))) t) 0
      = ((∑ l, (m l) ^ 2 * Real.exp (A l)) * (∑ l, Real.exp (A l))
          - (∑ l, m l * Real.exp (A l)) ^ 2) / (∑ l, Real.exp (A l)) ^ 2 :=
  (hasDerivAt_deriv_log_sum_exp_line A m).deriv

private theorem log_sum_exp_line_curvature_nonneg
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

private theorem hasDerivAt_log_one_sub_exp_neg_affine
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

private theorem hasDerivAt_log_sum_exp_affine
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

private theorem reactant_u_line {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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

private theorem reactant_denom_line {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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



private theorem reactant_u_update {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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

private theorem reactant_denom_update {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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

private theorem exp_sub_one_ne_zero' {x : ℝ} (hx : 0 < x) :
    Real.exp x - 1 ≠ 0 := by
  have h : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private theorem exp_neg_smul_eq' {x : ℝ} :
    Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x

private theorem hasDerivAt_deriv_log_one_sub_exp_neg_comp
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

private theorem hasDerivAt_deriv_log_sum_exp_comp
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


private theorem hasDerivAt_gfun {j : ℝ → ℝ} {j' j'' η : ℝ}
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

private theorem deriv_log_j_eventually_eq {j : ℝ → ℝ} {j' η : ℝ}
    (hjpos : 0 < j η) (hj : HasDerivAt j j' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    (fun t => deriv (fun s => Real.log (j s)) t) =ᶠ[𝓝 η] fun t => deriv j t / j t := by
  have hpos_ev : ∀ᶠ t in 𝓝 η, 0 < j t :=
    hj.continuousAt.eventually (lt_mem_nhds hjpos)
  filter_upwards [hpos_ev, hjdiff] with t ht htdiff
  exact (htdiff.hasDerivAt.log ht.ne').deriv

private theorem hasDerivAt_deriv_log_j {j : ℝ → ℝ} {j' j'' η : ℝ}
    (hjpos : 0 < j η) (hj : HasDerivAt j j' η)
    (hj2 : HasDerivAt (deriv j) j'' η)
    (hjdiff : ∀ᶠ t in 𝓝 η, DifferentiableAt ℝ j t) :
    HasDerivAt (fun t => deriv (fun s => Real.log (j s)) t)
      (j'' / j η - (j' / j η) ^ 2) η :=
  (hasDerivAt_gfun hjpos hj hj2).congr_of_eventuallyEq
    (deriv_log_j_eventually_eq hjpos hj hjdiff)

private theorem hasDerivAt_logBoundary_comp {q : ℕ} {σb jL : Fin q → ℝ} {j : ℝ → ℝ}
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

private theorem hasDerivAt_boundaryRatio_comp {q : ℕ} {jL : Fin q → ℝ} {j : ℝ → ℝ}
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

private theorem deriv_logBoundary_eventually_eq {q : ℕ} {σb jL : Fin q → ℝ}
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



private theorem hasDerivAt_lincomb_logBoundary {q : ℕ} {σb jL : Fin q → ℝ}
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

private theorem hasDerivAt_lincomb_boundary_slope {q : ℕ} {jL : Fin q → ℝ}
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

private theorem hasDerivAt_deriv_logBoundary_comp {q : ℕ} {σb jL : Fin q → ℝ}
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

private theorem hasDerivAt_deriv_lincomb_logBoundary {q : ℕ} {σb jL : Fin q → ℝ}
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


private theorem hasDerivAt_log_one_sub_exp_neg_comp {U : ℝ → ℝ} {U' η : ℝ}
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

private theorem hasDerivAt_log_sum_exp_comp {ι : Type*} [Fintype ι] [Nonempty ι]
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

private theorem sum_mul_neg_mul {ι : Type*} [Fintype ι] (c a r : ι → ℝ) :
    (∑ k, c k * (-a k * r k)) = -∑ k, c k * (a k * r k) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem sum_slopeY_mul_sigma2 {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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

private theorem partialSigma_mul_sum_eq {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)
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
    (hjL : ∀ k, 0 < jL k)
    (hjpos : 0 < j η) (hjlt : ∀ k, j η < jL k)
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
private theorem raw_deriv_eq_hessian_add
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

/-- Generic coupled curvature identity for a jointly concave logarithmic kernel
`G(η, σ)` coupled to a multi-species Nernst boundary layer. -/
theorem coupled_curvature_identity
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

private theorem smooth_j_deriv_facts {j : ℝ → ℝ} {η : ℝ}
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

private theorem hasDerivAt_logBoundarySigned_comp {q : ℕ} {σb jL ε : Fin q → ℝ}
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

private theorem hasDerivAt_boundarySlopeSigned_comp {q : ℕ} {jL ε : Fin q → ℝ}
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

private theorem deriv_logBoundarySigned_eventually_eq {q : ℕ} {σb jL ε : Fin q → ℝ}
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

private theorem hasDerivAt_deriv_logBoundarySigned_comp {q : ℕ} {σb jL ε : Fin q → ℝ}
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

private theorem boundarySlopeSigned_bounds {q : ℕ} {jL ε : Fin q → ℝ} {x : ℝ}
    (hjL : ∀ k, 0 < jL k) (hx : 0 < x)
    (hdom : ∀ k, 0 < 1 + ε k * (x / jL k))
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (k : Fin q) :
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

/-! ## Ohmic drop (measured potential) -/

/-- Measured potential `E = η + R_u j(η)` as a function of true overpotential. -/
def ohmicPotential (Ru : ℝ) (j : ℝ → ℝ) : ℝ → ℝ := fun t => t + Ru * j t

/-- Second-derivative identity for the logarithm of the current as a function of
measured potential `E = η + R_u j(η)`. -/
theorem ohmic_curvature_identity
    {Ru η g g' : ℝ} {j M : ℝ → ℝ}
    (hRu : 0 ≤ Ru)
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

end

end Conjectures.MechanismFalsification.Transport
