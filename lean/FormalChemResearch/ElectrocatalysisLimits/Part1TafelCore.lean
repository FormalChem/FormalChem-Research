/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: Gibbs exponential family of the unicyclic mechanism, global Tafel
envelope and negative-variance no-go.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Common
public import Chemlib.Electrochemistry.TafelKinetics
public import Chemlib.Electrochemistry.TafelIdentifiability.Foundations
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry
open scoped BigOperators Fin.NatCast

noncomputable section

variable {m : ℕ} [NeZero m]

namespace UnicyclicECatParams

variable (p : UnicyclicECatParams m)

/-- Gibbs (Christiansen) probability weight of the pair `(i, j)` at overpotential `η`. -/
def gibbsWeight (η : ℝ) (i j : Fin m) : ℝ :=
  christiansenTerm (p.kFwd η) (p.kRev η) i j / p.denom η

/-- The Gibbs-averaged apparent transfer coefficient `α̃(η)`. -/
def alphaTilde (η : ℝ) : ℝ := ∑ i, ∑ j, p.gibbsWeight η i j * p.slopeX i j

/-- The Gibbs variance `V(η)` of the effective transfer coefficient `X(i,j)`. -/
def slopeVar (η : ℝ) : ℝ :=
  ∑ i, ∑ j, p.gibbsWeight η i j * (p.slopeX i j - p.alphaTilde η) ^ 2

/-- Apparent transfer coefficient including the Nernst back-reaction pole. -/
def alphaApp (η : ℝ) : ℝ :=
  p.alphaTilde η + p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1)

/-- Instantaneous Tafel slope `b(η) = ln 10 / (f α_app(η))`, via the native upstream
`Chemlib.Electrochemistry.TafelKinetics.tafelSlope`. -/
def tafelSlope (η : ℝ) : ℝ :=
  Chemlib.Electrochemistry.TafelKinetics.tafelSlope (p.alphaApp η) p.f

theorem tafelSlope_eq (η : ℝ) : p.tafelSlope η = Real.log 10 / (p.f * p.alphaApp η) := by
  rw [tafelSlope, Chemlib.Electrochemistry.TafelKinetics.tafelSlope]
  ring

/-- Unnormalised Christiansen weight in exponential form. -/
def expTerm (η : ℝ) (i j : Fin m) : ℝ :=
  Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η)

/-- Unnormalised first moment `∑∑ T(i,j) X(i,j)`. -/
def sumTX (η : ℝ) : ℝ := ∑ i, ∑ j, p.expTerm η i j * p.slopeX i j

/-- Unnormalised second moment `∑∑ T(i,j) X(i,j)²`. -/
def sumTX2 (η : ℝ) : ℝ := ∑ i, ∑ j, p.expTerm η i j * p.slopeX i j ^ 2

theorem gibbsWeight_eq_expTerm (η : ℝ) (i j : Fin m) :
    p.gibbsWeight η i j = p.expTerm η i j / p.denom η := by
  rw [gibbsWeight, p.christiansenTerm_eq_exp, expTerm]

theorem denom_eq_sum_expTerm (η : ℝ) :
    p.denom η = ∑ i, ∑ j, p.expTerm η i j := by
  rw [p.denom_eq_sum_exp]
  rfl

theorem gibbsWeight_pos (η : ℝ) (i j : Fin m) : 0 < p.gibbsWeight η i j :=
  div_pos (christiansenTerm_pos (p.kFwd_pos η) (p.kRev_pos η) i j) (p.denom_pos η)

theorem sum_gibbsWeight_eq_one (η : ℝ) : ∑ i, ∑ j, p.gibbsWeight η i j = 1 := by
  have hd : p.denom η ≠ 0 := (p.denom_pos η).ne'
  simp only [gibbsWeight_eq_expTerm, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← p.denom_eq_sum_expTerm, mul_inv_cancel₀ hd]

/-- The weight `w = T / Z` pulls out of the double sum. -/
theorem sum_gibbsWeight_mul_eq (η : ℝ) (X : Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, p.gibbsWeight η i j * X i j = (∑ i, ∑ j, p.expTerm η i j * X i j) / p.denom η := by
  have hterm : ∀ i j, p.gibbsWeight η i j * X i j = p.expTerm η i j * X i j / p.denom η := by
    intro i j
    rw [gibbsWeight_eq_expTerm, div_mul_eq_mul_div]
  simp only [hterm, ← Finset.sum_div]

theorem alphaTilde_eq (η : ℝ) : p.alphaTilde η = p.sumTX η / p.denom η := by
  have hpull := p.sum_gibbsWeight_mul_eq η p.slopeX
  simpa [alphaTilde, sumTX] using hpull

/-- Finite weighted expansion of a variance around an arbitrary centre. -/
theorem sum_mul_sq_sub {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (μ : ℝ) :
    ∑ x ∈ s, w x * (X x - μ) ^ 2
      = ∑ x ∈ s, w x * X x ^ 2 - 2 * μ * ∑ x ∈ s, w x * X x + μ ^ 2 * ∑ x ∈ s, w x := by
  have h : ∀ x, w x * (X x - μ) ^ 2 = w x * X x ^ 2 - 2 * μ * (w x * X x) + μ ^ 2 * w x := by
    intro x; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem sum_expTerm_variance_expand (η : ℝ) :
    ∑ i, ∑ j, p.expTerm η i j * (p.slopeX i j - p.alphaTilde η) ^ 2
      = p.sumTX2 η - 2 * p.alphaTilde η * p.sumTX η + p.alphaTilde η ^ 2 * p.denom η := by
  simp only [sum_mul_sq_sub]
  unfold sumTX2 sumTX
  rw [p.denom_eq_sum_expTerm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem slopeVar_eq (η : ℝ) :
    p.slopeVar η = p.sumTX2 η / p.denom η - (p.sumTX η / p.denom η) ^ 2 := by
  have hexp := p.sum_expTerm_variance_expand η
  have hα := p.alphaTilde_eq η
  have hpull : p.slopeVar η
      = (∑ i, ∑ j, p.expTerm η i j * (p.slopeX i j - p.alphaTilde η) ^ 2) / p.denom η := by
    unfold slopeVar
    rw [p.sum_gibbsWeight_mul_eq η (fun i j => (p.slopeX i j - p.alphaTilde η) ^ 2)]
  rw [hpull, hexp, hα]
  have hd : p.denom η ≠ 0 := (p.denom_pos η).ne'
  field_simp
  ring

theorem slopeVar_nonneg (η : ℝ) : 0 ≤ p.slopeVar η := by
  unfold slopeVar
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (p.gibbsWeight_pos η i j).le (sq_nonneg _)

theorem hasDerivAt_expTerm (η : ℝ) (i j : Fin m) :
    HasDerivAt (fun t => p.expTerm t i j) (-(p.slopeX i j * p.f) * p.expTerm η i j) η := by
  have hlin : HasDerivAt (fun t : ℝ => p.logTerm0 i j - p.slopeX i j * p.f * t)
      (-(p.slopeX i j * p.f)) η := by
    have h : HasDerivAt (fun t : ℝ => p.slopeX i j * p.f * t) (p.slopeX i j * p.f) η := by
      simpa using (hasDerivAt_id η).const_mul (p.slopeX i j * p.f)
    simpa using h.const_sub (p.logTerm0 i j)
  simpa only [expTerm, mul_comm, mul_left_comm, mul_assoc] using hlin.exp

theorem sum_expTerm_deriv_zero (η : ℝ) :
    ∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η i j) = -(p.f) * p.sumTX η := by
  have hterm : ∀ i j, (-(p.slopeX i j * p.f) * p.expTerm η i j)
      = -(p.f) * (p.expTerm η i j * p.slopeX i j) := by
    intro i j; ring
  unfold sumTX
  simp only [hterm, ← Finset.mul_sum]

theorem sum_expTerm_deriv_one (η : ℝ) :
    ∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η i j) * p.slopeX i j
      = -(p.f) * p.sumTX2 η := by
  have hterm : ∀ i j, (-(p.slopeX i j * p.f) * p.expTerm η i j) * p.slopeX i j
      = -(p.f) * (p.expTerm η i j * p.slopeX i j ^ 2) := by
    intro i j; ring
  unfold sumTX2
  simp only [hterm, ← Finset.mul_sum]

theorem hasDerivAt_denom (η : ℝ) : HasDerivAt p.denom (-(p.f) * p.sumTX η) η := by
  have h : HasDerivAt (fun t => ∑ i, ∑ j, p.expTerm t i j) (-(p.f) * p.sumTX η) η := by
    have h1 : HasDerivAt (fun t => ∑ i, ∑ j, p.expTerm t i j)
        (∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η i j)) η :=
      HasDerivAt.fun_sum fun i _ =>
        HasDerivAt.fun_sum fun j _ => p.hasDerivAt_expTerm η i j
    simpa only [p.sum_expTerm_deriv_zero η] using h1
  have hfun : p.denom = fun t => ∑ i, ∑ j, p.expTerm t i j := by
    funext t; exact p.denom_eq_sum_expTerm t
  rw [hfun]
  exact h

theorem hasDerivAt_sumTX (η : ℝ) : HasDerivAt p.sumTX (-(p.f) * p.sumTX2 η) η := by
  have h : HasDerivAt (fun t => ∑ i, ∑ j, p.expTerm t i j * p.slopeX i j)
      (-(p.f) * p.sumTX2 η) η := by
    have h1 : HasDerivAt (fun t => ∑ i, ∑ j, p.expTerm t i j * p.slopeX i j)
        (∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η i j) * p.slopeX i j) η :=
      HasDerivAt.fun_sum fun i _ =>
        HasDerivAt.fun_sum fun j _ => (p.hasDerivAt_expTerm η i j).mul_const (p.slopeX i j)
    simpa only [p.sum_expTerm_deriv_one η] using h1
  have hfun : p.sumTX = fun t => ∑ i, ∑ j, p.expTerm t i j * p.slopeX i j := rfl
  rw [hfun]
  exact h

/-- Theorem 2A.1: the derivative of `-log Z` is `f α̃`. -/
theorem hasDerivAt_neg_log_denom (η : ℝ) :
    HasDerivAt (fun t => -Real.log (p.denom t)) (p.f * p.alphaTilde η) η := by
  have h := (p.hasDerivAt_denom η).log (p.denom_pos η).ne'
  have hv : (-(p.f) * p.sumTX η) / p.denom η = -(p.f * p.alphaTilde η) := by
    rw [p.alphaTilde_eq η]
    have hd : p.denom η ≠ 0 := (p.denom_pos η).ne'
    field_simp
  rw [hv] at h
  have hfun' : (-fun y => Real.log (p.denom y)) = fun t => -Real.log (p.denom t) := by
    funext t; simp
  have hneg := h.neg
  rw [hfun'] at hneg
  simpa using hneg

/-- Theorem 2B.1: the derivative of `α̃` is `-f V`. -/
theorem hasDerivAt_alphaTilde (η : ℝ) : HasDerivAt p.alphaTilde (-p.f * p.slopeVar η) η := by
  have h := (p.hasDerivAt_sumTX η).div (p.hasDerivAt_denom η) (p.denom_pos η).ne'
  have hfun : p.alphaTilde = fun t => p.sumTX t / p.denom t := by
    funext t; exact p.alphaTilde_eq t
  rw [hfun]
  convert h using 1
  rw [p.slopeVar_eq η]
  have hd : p.denom η ≠ 0 := (p.denom_pos η).ne'
  field_simp
  ring

/-- Weighted averages of bounded random variables stay bounded (lower bound). -/
theorem weighted_le_of_forall_le {ι : Type*} [Fintype ι] {w X : ι → ℝ} {a : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (h : ∀ x, a ≤ X x) :
    a ≤ ∑ x, w x * X x := by
  calc a = ∑ x, w x * a := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ x, w x * X x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

/-- Weighted averages of bounded random variables stay bounded (upper bound). -/
theorem forall_le_weighted {ι : Type*} [Fintype ι] {w X : ι → ℝ} {b : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (h : ∀ x, X x ≤ b) :
    ∑ x, w x * X x ≤ b := by
  calc ∑ x, w x * X x ≤ ∑ x, w x * b :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
    _ = b := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Theorem 2A.2 (first half): `α̃` lies between the extreme values of `X`. -/
theorem alphaTilde_mem_Icc_of_bounds {a b : ℝ} (η : ℝ)
    (h : ∀ i j, a ≤ p.slopeX i j ∧ p.slopeX i j ≤ b) :
    a ≤ p.alphaTilde η ∧ p.alphaTilde η ≤ b := by
  have hw : ∀ x : Fin m × Fin m, 0 ≤ p.gibbsWeight η x.1 x.2 :=
    fun x => (p.gibbsWeight_pos η x.1 x.2).le
  have hsum : ∑ x : Fin m × Fin m, p.gibbsWeight η x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact p.sum_gibbsWeight_eq_one η
  constructor
  · have h1 := weighted_le_of_forall_le hw hsum (fun x => (h x.1 x.2).1)
    rw [Fintype.sum_prod_type] at h1
    simpa [alphaTilde] using h1
  · have h1 := forall_le_weighted hw hsum (fun x => (h x.1 x.2).2)
    rw [Fintype.sum_prod_type] at h1
    simpa [alphaTilde] using h1

/-- Cumulated electron count is the cyclic distance when all `n i = 1`. -/
theorem cumElec_eq_val_of_unit (hn : ∀ i, p.n i = 1) (j i : Fin m) :
    p.cumElec j i = ((i - j).val : ℝ) := by
  unfold cumElec cyclicDist
  rw [Finset.sum_congr rfl (fun r _ => hn (j + (r.val : Fin m)))]
  simp

/-- Theorem 2A.2 (second half): envelope bound for unit electron counts. -/
theorem alphaTilde_envelope_unit_n {αMin αMax : ℝ} (η : ℝ)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    αMin ≤ p.alphaTilde η ∧ p.alphaTilde η ≤ ((m - 1 : ℕ) : ℝ) + αMax := by
  have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hmpos]
    norm_num
  refine p.alphaTilde_mem_Icc_of_bounds η (fun i j => ?_)
  have hcum : ((i - j).val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have h1 : (i - j).val ≤ m - 1 := Nat.le_sub_one_of_lt (i - j).isLt
    exact_mod_cast h1
  constructor
  · have h := (hα i).1
    have h0 : (0 : ℝ) ≤ ((i - j).val : ℝ) := Nat.cast_nonneg _
    simp only [slopeX, p.cumElec_eq_val_of_unit hn j i, hn i, mul_one]
    linarith
  · have h := (hα i).2
    simp only [slopeX, p.cumElec_eq_val_of_unit hn j i, hn i, mul_one]
    linarith

/-- Theorem 2A.3 (preparatory): `α̃ ≥ 0` for nonnegative electron counts and transfer coefficients. -/
theorem alphaTilde_nonneg (η : ℝ) (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    0 ≤ p.alphaTilde η := by
  have hX : ∀ i j, 0 ≤ p.slopeX i j := by
    intro i j
    have hc : 0 ≤ p.cumElec j i := by
      unfold cumElec
      exact Finset.sum_nonneg fun r _ => hn _
    exact add_nonneg hc (mul_nonneg (hα i) (hn i))
  have hw : ∀ x : Fin m × Fin m, 0 ≤ p.gibbsWeight η x.1 x.2 :=
    fun x => (p.gibbsWeight_pos η x.1 x.2).le
  have hsum : ∑ x : Fin m × Fin m, p.gibbsWeight η x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact p.sum_gibbsWeight_eq_one η
  have h1 := weighted_le_of_forall_le hw hsum (fun x => hX x.1 x.2)
  rw [Fintype.sum_prod_type] at h1
  simpa [alphaTilde] using h1

/-- The Nernst pole term is strictly positive at positive overpotential. -/
theorem nernstTerm_pos {η : ℝ} (hη : 0 < η) :
    0 < p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) := by
  have hc : 0 < p.nTotal * p.f := mul_pos p.n_total_pos p.f_pos
  have hexp : 1 < Real.exp (p.nTotal * p.f * η) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hden : 0 < Real.exp (p.nTotal * p.f * η) - 1 := by linarith
  exact div_pos p.n_total_pos hden

theorem alphaApp_pos_of_nonneg {η : ℝ} (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i)
    (hη : 0 < η) : 0 < p.alphaApp η :=
  add_pos_of_nonneg_of_pos (p.alphaTilde_nonneg η hn hα) (p.nernstTerm_pos hη)

/-- Theorem 2A.3: the log-flux derivative is strictly positive in the anodic region. -/
theorem log_flux_deriv_pos_of_nonneg (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i)
    {η : ℝ} (hη : 0 < η) : 0 < p.f * p.alphaApp η :=
  mul_pos p.f_pos (p.alphaApp_pos_of_nonneg hn hα hη)

/-- Auxiliary derivative computation `d/dη (1 - e^{-n_e f η})`. -/
theorem hasDerivAt_one_sub_exp (η : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-p.nTotal * p.f * t))
      (p.nTotal * p.f * Real.exp (-p.nTotal * p.f * η)) η := by
  have h1 : HasDerivAt (fun t : ℝ => -p.nTotal * p.f * t) (-p.nTotal * p.f) η := by
    simpa [mul_assoc] using (hasDerivAt_id η).const_mul (-p.nTotal * p.f)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-p.nTotal * p.f * t))
      (Real.exp (-p.nTotal * p.f * η) * (-p.nTotal * p.f)) η := h1.exp
  have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-p.nTotal * p.f * t))
      (-(Real.exp (-p.nTotal * p.f * η) * (-p.nTotal * p.f))) η := h2.const_sub 1
  convert h3 using 1
  ring

/-- The Nernst factor is nonzero at positive overpotential. -/
theorem one_sub_exp_ne_zero {η : ℝ} (hη : 0 < η) :
    1 - Real.exp (-p.nTotal * p.f * η) ≠ 0 := by
  have hc : 0 < p.nTotal * p.f := mul_pos p.n_total_pos p.f_pos
  have : Real.exp (-p.nTotal * p.f * η) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  linarith

/-- Algebra: `c e^{-cη} / (1 - e^{-cη}) = c / (e^{cη} - 1)` for `c η > 0`. -/
theorem exp_neg_div_one_sub {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    c * Real.exp (-(c * η)) / (1 - Real.exp (-(c * η))) = c / (Real.exp (c * η) - 1) := by
  have hE : Real.exp (-(c * η)) = (Real.exp (c * η))⁻¹ := by
    rw [← Real.exp_neg]
  have hpos : 0 < Real.exp (c * η) := Real.exp_pos _
  have hE1 : Real.exp (c * η) ≠ 1 := by
    intro h
    have : c * η = 0 := by
      have := congrArg Real.log h
      simpa using this
    nlinarith
  have hne : 1 - (Real.exp (c * η))⁻¹ ≠ 0 := by
    intro h
    apply hE1
    have h' : (Real.exp (c * η))⁻¹ = 1 := by linarith
    exact inv_eq_one.mp h'
  rw [hE]
  field_simp

/-- Theorem 2A.1: derivative of the log of the net flux. -/
theorem hasDerivAt_log_flux {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun t => Real.log (p.flux t)) (p.f * p.alphaApp η) η := by
  have hc : 0 < p.nTotal * p.f := mul_pos p.n_total_pos p.f_pos
  have h1 := (p.hasDerivAt_one_sub_exp η).log (p.one_sub_exp_ne_zero hη)
  have h2 := p.hasDerivAt_neg_log_denom η
  have hsum := h1.add h2
  have hval : p.nTotal * p.f * Real.exp (-p.nTotal * p.f * η) /
        (1 - Real.exp (-p.nTotal * p.f * η)) + p.f * p.alphaTilde η = p.f * p.alphaApp η := by
    have harg : (-p.nTotal * p.f * η : ℝ) = -((p.nTotal * p.f) * η) := by ring
    have hkey : p.nTotal * p.f * Real.exp (-p.nTotal * p.f * η) /
        (1 - Real.exp (-p.nTotal * p.f * η))
        = p.f * p.nTotal / (Real.exp (p.nTotal * p.f * η) - 1) := by
      simp only [harg]
      rw [exp_neg_div_one_sub (c := p.nTotal * p.f) (η := η) hc hη]
      ring
    rw [hkey]
    unfold alphaApp
    field_simp
    ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hη] with t ht
  have hpos : 0 < p.flux t := p.flux_pos_of_eta_pos ht
  rw [p.flux_eq_exp_ratio t, Real.log_div (p.one_sub_exp_ne_zero ht) (p.denom_pos t).ne']
  rfl

/-- Derivative of the net flux itself. -/
theorem hasDerivAt_flux {η : ℝ} (hη : 0 < η) :
    HasDerivAt p.flux (p.flux η * (p.f * p.alphaApp η)) η := by
  have h := p.hasDerivAt_log_flux hη
  have heq : p.flux =ᶠ[nhds η] fun t => Real.exp (Real.log (p.flux t)) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    exact (Real.exp_log (p.flux_pos_of_eta_pos ht)).symm
  have hexp : HasDerivAt (fun t => Real.exp (Real.log (p.flux t)))
      (Real.exp (Real.log (p.flux η)) * (p.f * p.alphaApp η)) η := h.exp
  rw [Real.exp_log (p.flux_pos_of_eta_pos hη)] at hexp
  exact hexp.congr_of_eventuallyEq heq

/-- Theorem 2A.3: strict monotonicity of `log J` on the anodic region. -/
theorem strictMonoOn_log_flux (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    StrictMonoOn (fun t => Real.log (p.flux t)) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (p.hasDerivAt_log_flux hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(p.hasDerivAt_log_flux hx).deriv]
    exact p.log_flux_deriv_pos_of_nonneg hn hα hx

/-- Theorem 2A.3: strict monotonicity of the net flux on the anodic region. -/
theorem strictMonoOn_flux (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    StrictMonoOn p.flux (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (p.hasDerivAt_flux hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(p.hasDerivAt_flux hx).deriv]
    exact mul_pos (p.flux_pos_of_eta_pos hx) (p.log_flux_deriv_pos_of_nonneg hn hα hx)

/-- The variance vanishes when `m = 1`: every effective transfer coefficient coincides. -/
theorem slopeVar_eq_zero_of_m_one (h : m = 1) (η : ℝ) : p.slopeVar η = 0 := by
  subst h
  have hconst : ∀ i j : Fin 1, p.slopeX i j = p.slopeX 0 0 := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hα : p.alphaTilde η = p.slopeX 0 0 := by
    have hs := p.sum_gibbsWeight_eq_one η
    unfold alphaTilde
    simp only [hconst]
    calc ∑ i, ∑ j, p.gibbsWeight η i j * p.slopeX 0 0
        = (∑ i, ∑ j, p.gibbsWeight η i j) * p.slopeX 0 0 := by simp only [Finset.sum_mul]
      _ = p.slopeX 0 0 := by rw [hs, one_mul]
  unfold slopeVar
  simp only [hconst, hα, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero]

/-- Theorem 2B.2 (strict side): for `m ≥ 2` the Gibbs variance is strictly positive. -/
theorem slopeVar_pos_of_two_le (h2 : 2 ≤ m) (η : ℝ) : 0 < p.slopeVar η := by
  have hm1 : 1 < m := by omega
  obtain ⟨k, hk⟩ : ∃ k : Fin m, p.n k ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum : ∑ i, p.n i = 0 := Finset.sum_eq_zero fun i _ => h i
    linarith [p.n_total_pos]
  have hdiff : p.slopeX (k + 1) k - p.slopeX (k + 1) (k + 1) = p.n k := by
    simp only [slopeX, p.cumElec_succ k hm1, p.cumElec_self]
    ring
  have hne : p.slopeX (k + 1) k ≠ p.slopeX (k + 1) (k + 1) := by
    intro h
    rw [h, sub_self] at hdiff
    exact hk hdiff.symm
  have hinner : 0 < ∑ j, p.gibbsWeight η (k + 1) j * (p.slopeX (k + 1) j - p.alphaTilde η) ^ 2 := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (p.gibbsWeight_pos η (k + 1) j).le (sq_nonneg _)) ?_
    by_cases hA : p.slopeX (k + 1) k = p.alphaTilde η
    · refine ⟨k + 1, Finset.mem_univ _, ?_⟩
      have hB : p.slopeX (k + 1) (k + 1) ≠ p.alphaTilde η := by
        intro hB
        exact hne (by rw [hA, hB])
      have hx : p.slopeX (k + 1) (k + 1) - p.alphaTilde η ≠ 0 := sub_ne_zero.mpr hB
      have hsq : 0 < (p.slopeX (k + 1) (k + 1) - p.alphaTilde η) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
      exact mul_pos (p.gibbsWeight_pos η (k + 1) (k + 1)) hsq
    · refine ⟨k, Finset.mem_univ _, ?_⟩
      have hx : p.slopeX (k + 1) k - p.alphaTilde η ≠ 0 := sub_ne_zero.mpr hA
      have hsq : 0 < (p.slopeX (k + 1) k - p.alphaTilde η) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
      exact mul_pos (p.gibbsWeight_pos η (k + 1) k) hsq
  unfold slopeVar
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p.gibbsWeight_pos η i j).le (sq_nonneg _)) ⟨k + 1, Finset.mem_univ _, hinner⟩

/-- Theorem 2B.2: exact iff characterisation `V(η) = 0 ↔ m = 1`. -/
theorem slopeVar_eq_zero_iff (η : ℝ) : p.slopeVar η = 0 ↔ m = 1 := by
  constructor
  · intro hzero
    by_contra hne
    have h2 : 2 ≤ m := by
      have := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      omega
    exact (p.slopeVar_pos_of_two_le h2 η).ne' hzero
  · intro hm
    exact p.slopeVar_eq_zero_of_m_one hm η

/-- Theorem 2B.2: exact iff characterisation `V(η) > 0 ↔ 2 ≤ m`. -/
theorem slopeVar_pos_iff (η : ℝ) : 0 < p.slopeVar η ↔ 2 ≤ m := by
  constructor
  · intro hpos
    by_contra hlt
    have hm1 : m = 1 := by
      have := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      omega
    rw [p.slopeVar_eq_zero_of_m_one hm1 η] at hpos
    exact lt_irrefl 0 hpos
  · intro h2
    exact p.slopeVar_pos_of_two_le h2 η

/-- The second derivative of `α_app` is strictly negative on the anodic region. -/
theorem alphaApp_deriv_neg {η : ℝ} (hη : 0 < η) :
    p.f * (-p.slopeVar η - (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
      (Real.exp (p.nTotal * p.f * η) - 1) ^ 2) < 0 := by
  have hc : 0 < p.nTotal * p.f := mul_pos p.n_total_pos p.f_pos
  have hEpos : 0 < Real.exp (p.nTotal * p.f * η) := Real.exp_pos _
  have hgt : 1 < Real.exp (p.nTotal * p.f * η) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hden : 0 < (Real.exp (p.nTotal * p.f * η) - 1) ^ 2 := pow_pos (by linarith) 2
  have hq : 0 < (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
      (Real.exp (p.nTotal * p.f * η) - 1) ^ 2 :=
    div_pos (mul_pos (pow_pos p.n_total_pos 2) hEpos) hden
  have hV := p.slopeVar_nonneg η
  have hinner : -p.slopeVar η - (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
      (Real.exp (p.nTotal * p.f * η) - 1) ^ 2 < 0 := by linarith
  nlinarith [p.f_pos]

/-- Theorem 2B.3: derivative of the apparent transfer coefficient `α_app`. -/
theorem hasDerivAt_alphaApp {η : ℝ} (_hη : 0 < η) :
    HasDerivAt p.alphaApp
      (p.f * (-p.slopeVar η - (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
        (Real.exp (p.nTotal * p.f * η) - 1) ^ 2)) η := by
  have hc : 0 < p.nTotal * p.f := mul_pos p.n_total_pos p.f_pos
  have hE1 : Real.exp (p.nTotal * p.f * η) ≠ 1 := by
    intro h
    have : p.nTotal * p.f * η = 0 := by
      have := congrArg Real.log h
      simpa using this
    nlinarith
  have hEderiv : HasDerivAt (fun t : ℝ => Real.exp (p.nTotal * p.f * t))
      (Real.exp (p.nTotal * p.f * η) * (p.nTotal * p.f)) η := by
    have h : HasDerivAt (fun t : ℝ => p.nTotal * p.f * t) (p.nTotal * p.f) η := by
      simpa using (hasDerivAt_id η).const_mul (p.nTotal * p.f)
    simpa only [mul_comm] using h.exp
  have hden : HasDerivAt (fun t : ℝ => Real.exp (p.nTotal * p.f * t) - 1)
      (Real.exp (p.nTotal * p.f * η) * (p.nTotal * p.f)) η := hEderiv.sub_const 1
  have hinv := hden.inv (sub_ne_zero.mpr hE1)
  have hg := hinv.const_mul p.nTotal
  have hsum := (p.hasDerivAt_alphaTilde η).add hg
  have hfun : p.alphaApp = fun t => p.alphaTilde t + p.nTotal * (Real.exp (p.nTotal * p.f * t) - 1)⁻¹ := by
    funext t
    simp [alphaApp, div_eq_mul_inv]
  rw [hfun]
  convert hsum using 1
  have hne : Real.exp (p.nTotal * p.f * η) - 1 ≠ 0 := sub_ne_zero.mpr hE1
  field_simp
  ring

/-- Theorem 2B.3: exact second logarithmic derivative of the net flux on the anodic region. -/
theorem log_flux_second_deriv_eq {η : ℝ} (hη : 0 < η) :
    deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) η =
      p.f ^ 2 * (-p.slopeVar η - (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
        (Real.exp (p.nTotal * p.f * η) - 1) ^ 2) := by
  have heq : (fun t => deriv (fun s => Real.log (p.flux s)) t) =ᶠ[nhds η]
      (fun t => p.f * p.alphaApp t) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    exact (p.hasDerivAt_log_flux ht).deriv
  rw [heq.deriv_eq, deriv_const_mul_field, (p.hasDerivAt_alphaApp hη).deriv]
  ring

/-- Theorem 2B.3: strict log-concavity of the net flux on the anodic region. -/
theorem log_flux_second_deriv_neg {η : ℝ} (hη : 0 < η) :
    deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) η < 0 := by
  rw [p.log_flux_second_deriv_eq hη]
  have hD := p.alphaApp_deriv_neg hη
  have hpos : 0 < p.f := p.f_pos
  nlinarith

/-- Theorem 2B.3: `α_app` is strictly decreasing on the anodic region. -/
theorem strictAntiOn_alphaApp : StrictAntiOn p.alphaApp (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (p.hasDerivAt_alphaApp hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(p.hasDerivAt_alphaApp hx).deriv]
    exact p.alphaApp_deriv_neg hx

/-- Theorem 2B.3 (general positive-`α_app` consequence): without requiring `n_i ≥ 0` or `α_i ≥ 0`,
whenever `0 < η₁ < η₂` and `0 < α_app(η₂)`, the instantaneous Tafel slope strictly increases. -/
theorem tafelSlope_lt_of_alphaApp_pos {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hlt : η₁ < η₂)
    (hα₂ : 0 < p.alphaApp η₂) : p.tafelSlope η₁ < p.tafelSlope η₂ := by
  have hη₂ : 0 < η₂ := hη₁.trans hlt
  have hanti : p.alphaApp η₂ < p.alphaApp η₁ := p.strictAntiOn_alphaApp hη₁ hη₂ hlt
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hf := p.f_pos
  rw [p.tafelSlope_eq η₁, p.tafelSlope_eq η₂]
  exact div_lt_div_of_pos_left hlog (mul_pos hf hα₂) (mul_lt_mul_of_pos_left hanti hf)

/-- Derivative of the instantaneous Tafel slope. -/
theorem hasDerivAt_tafelSlope {η : ℝ} (hη : 0 < η)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    HasDerivAt p.tafelSlope
      (Real.log 10 * (-(p.f * (p.f * (-p.slopeVar η -
        (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
          (Real.exp (p.nTotal * p.f * η) - 1) ^ 2))) / (p.f * p.alphaApp η) ^ 2)) η := by
  have hαpos : 0 < p.alphaApp η := p.alphaApp_pos_of_nonneg hn hα hη
  have h1 := (p.hasDerivAt_alphaApp hη).const_mul p.f
  have h2 := h1.inv (mul_pos p.f_pos hαpos).ne'
  have h3 := h2.const_mul (Real.log 10)
  have hfun : p.tafelSlope = fun t => Real.log 10 * (p.f * p.alphaApp t)⁻¹ := by
    funext t
    simp [tafelSlope_eq, div_eq_mul_inv]
  rw [hfun]
  convert h3 using 1

/-- Theorem 2B.3 (consequence): the instantaneous Tafel slope is strictly increasing. -/
theorem tafelSlope_strictMonoOn (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    StrictMonoOn p.tafelSlope (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (p.hasDerivAt_tafelSlope hx hn hα).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(p.hasDerivAt_tafelSlope hx hn hα).deriv]
    have hD := p.alphaApp_deriv_neg hx
    have hαpos : 0 < p.f * p.alphaApp x := p.log_flux_deriv_pos_of_nonneg hn hα hx
    have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hnum : 0 < -(p.f * (p.f * (-p.slopeVar x -
        (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * x)) /
          (Real.exp (p.nTotal * p.f * x) - 1) ^ 2))) := by nlinarith [p.f_pos]
    exact mul_pos hlog (div_pos hnum (pow_pos hαpos 2))

/-- Popoviciu's inequality for an arbitrary finite probability distribution. -/
theorem finite_popoviciu {ι : Type*} [Fintype ι] (w X : ι → ℝ) (a b μ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (hμ : ∑ x, w x * X x = μ)
    (h : ∀ x, a ≤ X x ∧ X x ≤ b) :
    ∑ x, w x * (X x - μ) ^ 2 ≤ (b - a) ^ 2 / 4 := by
  have h1 := sum_mul_sq_sub (Finset.univ) w X μ
  have h2 := sum_mul_sq_sub (Finset.univ) w X ((a + b) / 2)
  have hid : ∑ x, w x * (X x - μ) ^ 2
      = ∑ x, w x * (X x - (a + b) / 2) ^ 2 - (μ - (a + b) / 2) ^ 2 := by
    rw [h1, h2, hsum, hμ]
    ring
  have hbound : ∑ x, w x * (X x - (a + b) / 2) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    have hpt : ∀ x, (X x - (a + b) / 2) ^ 2 ≤ (b - a) ^ 2 / 4 := by
      intro x
      have hx1 := (h x).1
      have hx2 := (h x).2
      have hy1 : 0 ≤ (b - a) / 2 + (X x - (a + b) / 2) := by linarith
      have hy2 : 0 ≤ (b - a) / 2 - (X x - (a + b) / 2) := by linarith
      nlinarith [mul_nonneg hy1 hy2]
    calc ∑ x, w x * (X x - (a + b) / 2) ^ 2 ≤ ∑ x, w x * ((b - a) ^ 2 / 4) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = (b - a) ^ 2 / 4 := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [hid]
  linarith [sq_nonneg (μ - (a + b) / 2)]

/-- Theorem 2B.4: Popoviciu curvature bounds for `(1/f) dα̃/dη`. -/
theorem alphaTilde_deriv_popoviciu_bounds {a b : ℝ} (η : ℝ)
    (h : ∀ i j, a ≤ p.slopeX i j ∧ p.slopeX i j ≤ b) :
    -((b - a) ^ 2 / 4) ≤ (1 / p.f) * deriv p.alphaTilde η ∧
      (1 / p.f) * deriv p.alphaTilde η ≤ 0 := by
  have hw : ∀ x : Fin m × Fin m, 0 ≤ p.gibbsWeight η x.1 x.2 :=
    fun x => (p.gibbsWeight_pos η x.1 x.2).le
  have hsum : ∑ x : Fin m × Fin m, p.gibbsWeight η x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact p.sum_gibbsWeight_eq_one η
  have hμ : ∑ x : Fin m × Fin m, p.gibbsWeight η x.1 x.2 * p.slopeX x.1 x.2
      = p.alphaTilde η := by
    rw [Fintype.sum_prod_type]
    rfl
  have hV : p.slopeVar η ≤ (b - a) ^ 2 / 4 := by
    have hb := finite_popoviciu (fun x : Fin m × Fin m => p.gibbsWeight η x.1 x.2)
      (fun x => p.slopeX x.1 x.2) a b (p.alphaTilde η) hw hsum hμ (fun x => h x.1 x.2)
    rw [Fintype.sum_prod_type] at hb
    simpa [slopeVar] using hb
  have hderiv : deriv p.alphaTilde η = -p.f * p.slopeVar η := (p.hasDerivAt_alphaTilde η).deriv
  rw [hderiv]
  have hf : p.f ≠ 0 := p.f_pos.ne'
  have hval : (1 / p.f) * (-p.f * p.slopeVar η) = -p.slopeVar η := by
    field_simp
  rw [hval]
  constructor <;> linarith [p.slopeVar_nonneg η, hV]

/-- Theorem 2B.4 (unit electron count form of the Popoviciu lower bound). -/
theorem alphaTilde_deriv_popoviciu_unit_n {αMin αMax : ℝ} (η : ℝ)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    -((((m - 1 : ℕ) : ℝ) + αMax - αMin) ^ 2 / 4) ≤ (1 / p.f) * deriv p.alphaTilde η := by
  have hbounds : ∀ i j, αMin ≤ p.slopeX i j ∧ p.slopeX i j ≤ ((m - 1 : ℕ) : ℝ) + αMax := by
    intro i j
    have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hcum : ((i - j).val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      have h1 : (i - j).val ≤ m - 1 := Nat.le_sub_one_of_lt (i - j).isLt
      exact_mod_cast h1
    constructor
    · have h := (hα i).1
      have h0 : (0 : ℝ) ≤ ((i - j).val : ℝ) := Nat.cast_nonneg _
      simp only [slopeX, p.cumElec_eq_val_of_unit hn j i, hn i, mul_one]
      linarith
    · have h := (hα i).2
      simp only [slopeX, p.cumElec_eq_val_of_unit hn j i, hn i, mul_one]
      linarith
  exact (p.alphaTilde_deriv_popoviciu_bounds η (a := αMin) hbounds).1


/-! ### Bridge to the native upstream Tafel observables -/

/-- The algebraic apparent transfer coefficient equals the native upstream
`Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha`
of the net flux on the anodic region. -/
theorem alphaApp_eq_apparentAlpha {η : ℝ} (hη : 0 < η) :
    p.alphaApp η =
      Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha
        p.f p.flux η := by
  rw [Chemlib.Electrochemistry.TafelIdentifiability.Foundations.apparentAlpha_eq_of_hasDerivAt
    (p.hasDerivAt_flux hη)]
  have hne : p.flux η ≠ 0 := (p.flux_pos_of_eta_pos hη).ne'
  field_simp [hne, p.f_pos.ne']

/-- The instantaneous Tafel slope equals the native upstream `localTafelSlope`. -/
theorem tafelSlope_eq_localTafelSlope {η : ℝ} (hη : 0 < η) :
    p.tafelSlope η =
      Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope
        p.f p.flux η := by
  rw [Chemlib.Electrochemistry.TafelIdentifiability.Foundations.localTafelSlope,
    ← p.alphaApp_eq_apparentAlpha hη, p.tafelSlope_eq]

/-- The instantaneous Tafel slope is the native decade voltage divided by `α_app`. -/
theorem tafelSlope_eq_decadeVoltage_div {η : ℝ} (hα : p.alphaApp η ≠ 0) :
    p.tafelSlope η =
      Chemlib.Electrochemistry.TafelIdentifiability.Foundations.decadeVoltage p.f /
        p.alphaApp η := by
  rw [p.tafelSlope_eq, Chemlib.Electrochemistry.TafelIdentifiability.Foundations.decadeVoltage]
  field_simp [hα, p.f_pos.ne']

end UnicyclicECatParams

end
end FormalChemResearch.ElectrocatalysisLimits
