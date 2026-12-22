import Chemlib.Electrochemistry.TafelIdentifiability.Foundations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# C1: Reaction-order / apparent-transfer-coefficient linkage for unicyclic mechanisms

This file formalises the parameter-free rigidity statement of Candidate Theorem C1
(mechanism falsification from macroscopic experiments). For an `m`-step unicyclic
mechanism with `q` reactants, arbitrary unknown rate constants, explicit electron
counts `n i > 0`, transfer coefficients `0 < α i ≤ 1` and nonnegative stoichiometry
`ν i k ≥ 0`, the exponential-family (Christiansen / Gibbs) representation of the
net flux is

  flux η σ = (1 - exp (-u η σ)) / Z η σ,
  u η σ = nTotal * f * η + ∑ k, N k * σ k,
  Z η σ = ∑ i j, exp (L0 i j - slopeX i j * f * η - ∑ k, slopeY i j k * σ k).

Both the apparent transfer coefficient `α_app = (1/f) ∂η log flux` and the
reaction order `p_k = ∂_{σ_k} log flux` are computed from the same Gibbs weights
`w i j = expTerm i j / Z`, and satisfy the coupled two-sided inequality

  rMin k * α_app ≤ p_k ≤ rMax k * α_app,
  rMin k = min_i (ν i k / n i),   rMax k = max_i (ν i k / (α i * n i)).

The inequality holds for every choice of unknown rate constants and every
`u > 0` (in particular it includes all reversible steps and the near-equilibrium
regime). The bounds collapse to an equality when `ν i k / n i` is constant and
`α i = 1`.

The definitions are self-contained (they do not depend on any module outside the
files listed in the imports) and are aligned with
`Chemlib.Electrochemistry.TafelIdentifiability.Foundations.reactionOrder` and
`.apparentAlpha`.
-/

namespace Conjectures.MechanismFalsification.ReactantOrders

open Chemlib.Electrochemistry.TafelIdentifiability.Foundations
open scoped BigOperators Fin.NatCast

noncomputable section

variable {m q : ℕ} [NeZero m]

/-- Raw data of an `m`-step unicyclic mechanism with `q` reactants.

`L0 i j` collects the reference (log-rate-constant) data of the
Christiansen term for the ordered pair `(i, j)`; `alpha i` is the transfer
coefficient of step `i`, `n i` its electron count, `stoich i k` the
stoichiometric coefficient of reactant `k` in step `i`, and `f = F / (R T)`. -/
structure ReactantOrderCycle (m q : ℕ) [NeZero m] where
  L0 : Fin m → Fin m → ℝ
  alpha : Fin m → ℝ
  n : Fin m → ℝ
  stoich : Fin m → Fin q → ℝ
  f : ℝ
  f_pos : 0 < f
  alpha_pos : ∀ i, 0 < alpha i
  alpha_le_one : ∀ i, alpha i ≤ 1
  n_pos : ∀ i, 0 < n i
  stoich_nonneg : ∀ i k, 0 ≤ stoich i k

namespace ReactantOrderCycle

variable (p : ReactantOrderCycle m q)

/-- Total electron count `n_tot = ∑ i, n i`. -/
def nTotal : ℝ := ∑ i, p.n i

/-- Total stoichiometry `N k = ∑ i, ν i k` of reactant `k`. -/
def N (k : Fin q) : ℝ := ∑ i, p.stoich i k

/-- Driving function `u η σ = n_tot * f * η + ∑ k, N k * σ k`. -/
def u (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  p.nTotal * p.f * η + ∑ k, p.N k * σ k

/-- Effective electron count `X i j` of the Christiansen term `(i, j)`. -/
def slopeX (i j : Fin m) : ℝ :=
  p.alpha i * p.n i + ∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m))

/-- Effective stoichiometry `Y k i j` of the Christiansen term `(i, j)`. -/
def slopeY (i j : Fin m) (k : Fin q) : ℝ :=
  p.stoich i k + ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k

/-- Logarithm of the unnormalised Christiansen weight. -/
def exponent (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) : ℝ :=
  p.L0 i j - p.slopeX i j * p.f * η - ∑ k, p.slopeY i j k * σ k

/-- Unnormalised Christiansen weight. -/
def expTerm (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) : ℝ :=
  Real.exp (p.exponent η σ i j)

/-- Christiansen denominator `Z = ∑ i j, expTerm i j`. -/
def denom (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, p.expTerm η σ i j

/-- Net forward current `flux = (1 - exp (-u)) / Z`. -/
def flux (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  (1 - Real.exp (-(p.u η σ))) / p.denom η σ

/-- Gibbs (Christiansen) weight `w i j = expTerm i j / Z`. -/
def gibbsWeight (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) : ℝ :=
  p.expTerm η σ i j / p.denom η σ

/-- Explicit Gibbs formula for the apparent transfer coefficient. -/
def alphaApp (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  (1 / (Real.exp (p.u η σ) - 1)) * p.nTotal +
    ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j

/-- Explicit Gibbs formula for the reaction order of reactant `k`. -/
def orderApp (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) : ℝ :=
  (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
    ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k

/-- Lower slope ratio `r_-^{(k)} = min_i (ν i k / n i)`. -/
def rMin (k : Fin q) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m => p.stoich i k / p.n i)

/-- Upper slope ratio `r_+^{(k)} = max_i (ν i k / (α i * n i))`. -/
def rMax (k : Fin q) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m => p.stoich i k / (p.alpha i * p.n i))

/-- Unnormalised first moment `∑ i j, expTerm i j * slopeX i j`. -/
private def sumX (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, p.expTerm η σ i j * p.slopeX i j

/-- Unnormalised first moment `∑ i j, expTerm i j * slopeY i j k`. -/
private def sumY (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) : ℝ :=
  ∑ i, ∑ j, p.expTerm η σ i j * p.slopeY i j k

/-! ### Positivity and normalisation of the Gibbs weights -/

theorem expTerm_pos (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) :
    0 < p.expTerm η σ i j := Real.exp_pos _

theorem denom_pos (η : ℝ) (σ : Fin q → ℝ) : 0 < p.denom η σ := by
  unfold denom
  exact Finset.sum_pos
    (fun i _ => Finset.sum_pos (fun j _ => p.expTerm_pos η σ i j) Finset.univ_nonempty)
    Finset.univ_nonempty

theorem gibbsWeight_pos (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) :
    0 < p.gibbsWeight η σ i j :=
  div_pos (p.expTerm_pos η σ i j) (p.denom_pos η σ)

theorem sum_gibbsWeight_eq_one (η : ℝ) (σ : Fin q → ℝ) :
    ∑ i, ∑ j, p.gibbsWeight η σ i j = 1 := by
  have hd : p.denom η σ ≠ 0 := (p.denom_pos η σ).ne'
  calc
    ∑ i, ∑ j, p.gibbsWeight η σ i j
        = (∑ i, ∑ j, p.expTerm η σ i j) / p.denom η σ := by
          simp [gibbsWeight, Finset.sum_div]
    _ = 1 := by
          rw [← denom]
          exact div_self hd

private theorem gibbs_sum_slopeX_eq (η : ℝ) (σ : Fin q → ℝ) :
    ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j = p.sumX η σ / p.denom η σ := by
  unfold gibbsWeight sumX
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]

private theorem gibbs_sum_slopeY_eq (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) :
    ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k = p.sumY η σ k / p.denom η σ := by
  unfold gibbsWeight sumY
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]

/-! ### Derivatives of the denominator and numerator -/

private theorem hasDerivAt_exponent_eta (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) :
    HasDerivAt (fun t => p.exponent t σ i j) (-(p.slopeX i j * p.f)) η := by
  have hlin : HasDerivAt (fun t : ℝ => p.slopeX i j * p.f * t) (p.slopeX i j * p.f) η := by
    simpa using (hasDerivAt_id η).const_mul (p.slopeX i j * p.f)
  have hfun : (fun t : ℝ => p.exponent t σ i j) =
      fun t => (p.L0 i j - ∑ k, p.slopeY i j k * σ k) - p.slopeX i j * p.f * t := by
    funext t
    unfold exponent
    ring
  rw [hfun]
  simpa using hlin.const_sub (p.L0 i j - ∑ k, p.slopeY i j k * σ k)

private theorem hasDerivAt_exponent_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) (i j : Fin m) :
    HasDerivAt (fun s => p.exponent η (Function.update σ k s) i j)
      (-(p.slopeY i j k)) (σ k) := by
  have hsum : ∀ s : ℝ, ∑ l, p.slopeY i j l * Function.update σ k s l =
      (∑ l ∈ Finset.univ.erase k, p.slopeY i j l * σ l) + p.slopeY i j k * s := by
    intro s
    calc
      ∑ l, p.slopeY i j l * Function.update σ k s l
          = p.slopeY i j k * Function.update σ k s k +
              ∑ l ∈ Finset.univ.erase k,
                p.slopeY i j l * Function.update σ k s l :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      _ = p.slopeY i j k * s +
              ∑ l ∈ Finset.univ.erase k, p.slopeY i j l * σ l := by
            rw [Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun l hl => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      _ = (∑ l ∈ Finset.univ.erase k, p.slopeY i j l * σ l) + p.slopeY i j k * s := by
            ring
  have hlin : HasDerivAt (fun s : ℝ => p.slopeY i j k * s) (p.slopeY i j k) (σ k) := by
    simpa using (hasDerivAt_id (σ k)).const_mul (p.slopeY i j k)
  have hfun : (fun s => p.exponent η (Function.update σ k s) i j) =
      fun s => (p.L0 i j - p.slopeX i j * p.f * η -
        ∑ l ∈ Finset.univ.erase k, p.slopeY i j l * σ l) - p.slopeY i j k * s := by
    funext s
    unfold exponent
    rw [hsum s]
    ring
  rw [hfun]
  simpa using hlin.const_sub (p.L0 i j - p.slopeX i j * p.f * η -
    ∑ l ∈ Finset.univ.erase k, p.slopeY i j l * σ l)

private theorem hasDerivAt_expTerm_eta (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) :
    HasDerivAt (fun t => p.expTerm t σ i j) (-(p.slopeX i j * p.f) * p.expTerm η σ i j) η := by
  have h := (p.hasDerivAt_exponent_eta η σ i j).exp
  simpa only [expTerm, mul_comm, mul_left_comm, mul_assoc] using h

private theorem hasDerivAt_expTerm_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) (i j : Fin m) :
    HasDerivAt (fun s => p.expTerm η (Function.update σ k s) i j)
      (-(p.slopeY i j k) * p.expTerm η σ i j) (σ k) := by
  have h := (p.hasDerivAt_exponent_sigma η σ k i j).exp
  have hupd : Function.update σ k (σ k) = σ := Function.update_eq_self k σ
  have hfun : (fun s => Real.exp (p.exponent η (Function.update σ k s) i j))
      = fun s => p.expTerm η (Function.update σ k s) i j := rfl
  have h' := h
  simp only [expTerm, hupd] at h' ⊢
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h'

private theorem sum_expTerm_deriv_eta (η : ℝ) (σ : Fin q → ℝ) :
    ∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η σ i j) = -(p.f) * p.sumX η σ := by
  have hterm : ∀ i j : Fin m, (-(p.slopeX i j * p.f) * p.expTerm η σ i j)
      = -(p.f) * (p.expTerm η σ i j * p.slopeX i j) := by
    intro i j
    ring
  unfold sumX
  simp only [hterm, ← Finset.mul_sum]

private theorem sum_expTerm_deriv_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) :
    ∑ i, ∑ j, (-(p.slopeY i j k) * p.expTerm η σ i j) = -p.sumY η σ k := by
  have hterm : ∀ i j : Fin m, (-(p.slopeY i j k) * p.expTerm η σ i j)
      = -(p.expTerm η σ i j * p.slopeY i j k) := by
    intro i j
    ring
  unfold sumY
  simp only [hterm, Finset.sum_neg_distrib]

private theorem hasDerivAt_denom_eta (η : ℝ) (σ : Fin q → ℝ) :
    HasDerivAt (fun t => p.denom t σ) (-(p.f) * p.sumX η σ) η := by
  have h1 : HasDerivAt (fun t => ∑ i, ∑ j, p.expTerm t σ i j)
      (∑ i, ∑ j, (-(p.slopeX i j * p.f) * p.expTerm η σ i j)) η :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => p.hasDerivAt_expTerm_eta η σ i j
  simp only [p.sum_expTerm_deriv_eta η σ] at h1
  exact h1

private theorem hasDerivAt_denom_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) :
    HasDerivAt (fun s => p.denom η (Function.update σ k s)) (-p.sumY η σ k) (σ k) := by
  have h1 : HasDerivAt (fun s => ∑ i, ∑ j, p.expTerm η (Function.update σ k s) i j)
      (∑ i, ∑ j, (-(p.slopeY i j k) * p.expTerm η σ i j)) (σ k) :=
    HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => p.hasDerivAt_expTerm_sigma η σ k i j
  simp only [p.sum_expTerm_deriv_sigma η σ k] at h1
  exact h1

/-! ### Derivatives of the driving function and polynomial identities -/

private theorem hasDerivAt_u_eta (η : ℝ) (σ : Fin q → ℝ) :
    HasDerivAt (fun t => p.u t σ) (p.nTotal * p.f) η := by
  have hlin : HasDerivAt (fun t : ℝ => p.nTotal * p.f * t) (p.nTotal * p.f) η := by
    simpa using (hasDerivAt_id η).const_mul (p.nTotal * p.f)
  have hfun : (fun t => p.u t σ) = fun t => p.nTotal * p.f * t + ∑ k, p.N k * σ k := by
    funext t
    unfold u
    ring
  rw [hfun]
  exact hlin.add_const _

private theorem hasDerivAt_u_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) :
    HasDerivAt (fun s => p.u η (Function.update σ k s)) (p.N k) (σ k) := by
  have hsum : ∀ s : ℝ, ∑ l, p.N l * Function.update σ k s l =
      (∑ l ∈ Finset.univ.erase k, p.N l * σ l) + p.N k * s := by
    intro s
    calc
      ∑ l, p.N l * Function.update σ k s l
          = p.N k * Function.update σ k s k +
              ∑ l ∈ Finset.univ.erase k, p.N l * Function.update σ k s l :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      _ = p.N k * s + ∑ l ∈ Finset.univ.erase k, p.N l * σ l := by
            rw [Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun l hl => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      _ = (∑ l ∈ Finset.univ.erase k, p.N l * σ l) + p.N k * s := by
            ring
  have hlin : HasDerivAt (fun s : ℝ => p.N k * s) (p.N k) (σ k) := by
    simpa using (hasDerivAt_id (σ k)).const_mul (p.N k)
  have hfun : (fun s => p.u η (Function.update σ k s)) =
      fun s => (p.nTotal * p.f * η + ∑ l ∈ Finset.univ.erase k, p.N l * σ l) +
        p.N k * s := by
    funext s
    unfold u
    rw [hsum s]
    ring
  rw [hfun]
  exact hlin.const_add _

/-! ### Explicit Gibbs representations of `α_app` and `p_k` -/

private theorem one_sub_exp_neg_pos {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    0 < 1 - Real.exp (-(p.u η σ)) := by
  have h : Real.exp (-(p.u η σ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

private theorem exp_pole_pos {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    0 < Real.exp (p.u η σ) - 1 := by
  have h : 1 < Real.exp (p.u η σ) := Real.one_lt_exp_iff.mpr hu
  linarith

private theorem exp_neg_div_one_sub_exp_neg {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    Real.exp (-(p.u η σ)) / (1 - Real.exp (-(p.u η σ)))
      = 1 / (Real.exp (p.u η σ) - 1) := by
  have hE : Real.exp (p.u η σ) - 1 ≠ 0 := (p.exp_pole_pos hu).ne'
  have hN : 1 - Real.exp (-(p.u η σ)) ≠ 0 := (p.one_sub_exp_neg_pos hu).ne'
  rw [Real.exp_neg]
  field_simp

private theorem flux_pos {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    0 < p.flux η σ :=
  div_pos (p.one_sub_exp_neg_pos hu) (p.denom_pos η σ)

/-- Derivative of the log flux with respect to the overpotential. -/
private theorem hasDerivAt_log_flux_eta (η : ℝ) (σ : Fin q → ℝ)
    (hu : 0 < p.u η σ) :
    HasDerivAt (fun t => Real.log (p.flux t σ)) (p.f * p.alphaApp η σ) η := by
  have hu' := p.hasDerivAt_u_eta η σ
  have hnum : HasDerivAt (fun t => 1 - Real.exp (-(p.u t σ)))
      (Real.exp (-(p.u η σ)) * (p.nTotal * p.f)) η := by
    have hneg : HasDerivAt (fun t => -(p.u t σ)) (-(p.nTotal * p.f)) η := hu'.neg
    have hsub := hneg.exp.const_sub 1
    convert hsub using 1
    ring
  have hden := p.hasDerivAt_denom_eta η σ
  have hN : 1 - Real.exp (-(p.u η σ)) ≠ 0 := (p.one_sub_exp_neg_pos hu).ne'
  have hD : p.denom η σ ≠ 0 := (p.denom_pos η σ).ne'
  have hlog_num := hnum.log hN
  have hlog_den := hden.log hD
  have hlog := hlog_num.sub hlog_den
  have hval : Real.exp (-(p.u η σ)) * (p.nTotal * p.f) /
        (1 - Real.exp (-(p.u η σ))) - (-(p.f) * p.sumX η σ) / p.denom η σ
      = p.f * p.alphaApp η σ := by
    have hX := p.gibbs_sum_slopeX_eq η σ
    have h1 : Real.exp (-(p.u η σ)) * (p.nTotal * p.f) /
          (1 - Real.exp (-(p.u η σ)))
        = p.f * p.nTotal * (1 / (Real.exp (p.u η σ) - 1)) := by
      have := p.exp_neg_div_one_sub_exp_neg hu
      calc
        Real.exp (-(p.u η σ)) * (p.nTotal * p.f) /
            (1 - Real.exp (-(p.u η σ)))
            = (Real.exp (-(p.u η σ)) / (1 - Real.exp (-(p.u η σ)))) *
                (p.nTotal * p.f) := by ring
        _ = (1 / (Real.exp (p.u η σ) - 1)) * (p.nTotal * p.f) := by rw [this]
        _ = p.f * p.nTotal * (1 / (Real.exp (p.u η σ) - 1)) := by ring
    have h2 : (-(p.f) * p.sumX η σ) / p.denom η σ
        = -(p.f * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j)) := by
      rw [hX]
      ring
    rw [h1, h2]
    unfold alphaApp
    ring
  rw [hval] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun t => p.u t σ) η := hu'.continuousAt
  have hev : ∀ᶠ t in nhds η, 0 < p.u t σ := hcont.eventually (lt_mem_nhds hu)
  filter_upwards [hev] with t ht
  unfold flux
  exact Real.log_div (p.one_sub_exp_neg_pos ht).ne' (p.denom_pos t σ).ne'

/-- Derivative of the flux with respect to the overpotential. -/
private theorem hasDerivAt_flux_eta (η : ℝ) (σ : Fin q → ℝ)
    (hu : 0 < p.u η σ) :
    HasDerivAt (fun t => p.flux t σ) (p.flux η σ * (p.f * p.alphaApp η σ)) η := by
  have hu' := p.hasDerivAt_u_eta η σ
  have hnum : HasDerivAt (fun t => 1 - Real.exp (-(p.u t σ)))
      (Real.exp (-(p.u η σ)) * (p.nTotal * p.f)) η := by
    have hneg : HasDerivAt (fun t => -(p.u t σ)) (-(p.nTotal * p.f)) η := hu'.neg
    have hsub := hneg.exp.const_sub 1
    convert hsub using 1
    ring
  have hden := p.hasDerivAt_denom_eta η σ
  have hD : p.denom η σ ≠ 0 := (p.denom_pos η σ).ne'
  have hq0 := hnum.div hden hD
  have hq : HasDerivAt (fun t => p.flux t σ)
      (((Real.exp (-(p.u η σ)) * (p.nTotal * p.f)) * p.denom η σ -
        (1 - Real.exp (-(p.u η σ))) * (-(p.f) * p.sumX η σ)) /
          p.denom η σ ^ 2) η := by
    refine hq0.congr_of_eventuallyEq ?_
    exact Filter.EventuallyEq.of_eq (by
      funext t
      rw [Pi.div_apply]
      rfl)
  have hfluxne : p.flux η σ ≠ 0 := (p.flux_pos hu).ne'
  have hdiff : DifferentiableAt ℝ (fun t => p.flux t σ) η := hq.differentiableAt
  have hlogd : deriv (fun t => Real.log (p.flux t σ)) η
      = deriv (fun t => p.flux t σ) η / p.flux η σ :=
    deriv.log hdiff hfluxne
  have hlogv : deriv (fun t => Real.log (p.flux t σ)) η = p.f * p.alphaApp η σ :=
    (p.hasDerivAt_log_flux_eta η σ hu).deriv
  have hderiv : deriv (fun t => p.flux t σ) η
      = p.flux η σ * (p.f * p.alphaApp η σ) := by
    have hdiv : deriv (fun t => p.flux t σ) η / p.flux η σ = p.f * p.alphaApp η σ := by
      rw [← hlogd, hlogv]
    calc
      deriv (fun t => p.flux t σ) η
          = p.flux η σ * (deriv (fun t => p.flux t σ) η / p.flux η σ) := by
            field_simp
      _ = p.flux η σ * (p.f * p.alphaApp η σ) := by rw [hdiv]
  rw [← hderiv, hq.deriv]
  exact hq

/-- Derivative of the log flux along a variation of the surface activity `σ k`. -/
private theorem hasDerivAt_log_flux_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q)
    (hu : 0 < p.u η σ) :
    HasDerivAt (fun s => Real.log (p.flux η (Function.update σ k s)))
      (p.orderApp η σ k) (σ k) := by
  have hu' := p.hasDerivAt_u_sigma η σ k
  have hupd : Function.update σ k (σ k) = σ := Function.update_eq_self k σ
  have hnum : HasDerivAt (fun s => 1 - Real.exp (-(p.u η (Function.update σ k s))))
      (Real.exp (-(p.u η σ)) * p.N k) (σ k) := by
    have hneg : HasDerivAt (fun s => -(p.u η (Function.update σ k s))) (-(p.N k)) (σ k) :=
      hu'.neg
    have hsub := hneg.exp.const_sub 1
    convert hsub using 1
    rw [hupd]
    ring
  have hden := p.hasDerivAt_denom_sigma η σ k
  have hN : 1 - Real.exp (-(p.u η σ)) ≠ 0 :=
    (p.one_sub_exp_neg_pos hu).ne'
  have hD : p.denom η σ ≠ 0 := (p.denom_pos η σ).ne'
  have hnum' : 1 - Real.exp (-(p.u η (Function.update σ k (σ k)))) ≠ 0 := by
    rwa [hupd]
  have hD' : p.denom η (Function.update σ k (σ k)) ≠ 0 := by
    rwa [hupd]
  have hlog_num := hnum.log hnum'
  have hlog_den := hden.log hD'
  rw [hupd] at hlog_den
  have hlog := hlog_num.sub hlog_den
  have hval : Real.exp (-(p.u η σ)) * p.N k / (1 - Real.exp (-(p.u η σ))) -
        (-p.sumY η σ k) / p.denom η σ = p.orderApp η σ k := by
    have hY := p.gibbs_sum_slopeY_eq η σ k
    have h1 : Real.exp (-(p.u η σ)) * p.N k / (1 - Real.exp (-(p.u η σ)))
        = (1 / (Real.exp (p.u η σ) - 1)) * p.N k := by
      have hpos := p.exp_neg_div_one_sub_exp_neg hu
      calc
        Real.exp (-(p.u η σ)) * p.N k / (1 - Real.exp (-(p.u η σ)))
            = (Real.exp (-(p.u η σ)) / (1 - Real.exp (-(p.u η σ)))) * p.N k := by ring
        _ = (1 / (Real.exp (p.u η σ) - 1)) * p.N k := by rw [hpos]
    have h2 : (-p.sumY η σ k) / p.denom η σ
        = -∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k := by
      rw [hY]
      ring
    rw [h1, h2]
    unfold orderApp
    ring
  rw [hupd] at hlog
  rw [hval] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun s => p.u η (Function.update σ k s)) (σ k) :=
    hu'.continuousAt
  have hu0 : 0 < p.u η (Function.update σ k (σ k)) := by rwa [hupd]
  have hev : ∀ᶠ s in nhds (σ k), 0 < p.u η (Function.update σ k s) :=
    hcont.eventually (lt_mem_nhds hu0)
  filter_upwards [hev] with s hs
  unfold flux
  exact Real.log_div (p.one_sub_exp_neg_pos hs).ne'
    (p.denom_pos η (Function.update σ k s)).ne'

/-- Derivative of the flux with respect to the surface activity `σ k`. -/
private theorem hasDerivAt_flux_sigma (η : ℝ) (σ : Fin q → ℝ) (k : Fin q)
    (hu : 0 < p.u η σ) :
    HasDerivAt (fun s => p.flux η (Function.update σ k s))
      (p.flux η σ * p.orderApp η σ k) (σ k) := by
  have hu' := p.hasDerivAt_u_sigma η σ k
  have hupd : Function.update σ k (σ k) = σ := Function.update_eq_self k σ
  have hnum : HasDerivAt (fun s => 1 - Real.exp (-(p.u η (Function.update σ k s))))
      (Real.exp (-(p.u η σ)) * p.N k) (σ k) := by
    have hneg : HasDerivAt (fun s => -(p.u η (Function.update σ k s))) (-(p.N k)) (σ k) :=
      hu'.neg
    have hsub := hneg.exp.const_sub 1
    convert hsub using 1
    rw [hupd]
    ring
  have hden := p.hasDerivAt_denom_sigma η σ k
  have hD : p.denom η σ ≠ 0 := (p.denom_pos η σ).ne'
  have hD' : p.denom η (Function.update σ k (σ k)) ≠ 0 := by
    rwa [hupd]
  have hq0 := hnum.div hden hD'
  rw [hupd] at hq0
  have hfun : (fun s => p.flux η (Function.update σ k s)) =
      ((fun s => 1 - Real.exp (-(p.u η (Function.update σ k s)))) /
        (fun s => p.denom η (Function.update σ k s))) := by
    funext s
    rw [Pi.div_apply]
    rfl
  have hq : HasDerivAt (fun s => p.flux η (Function.update σ k s))
      (((Real.exp (-(p.u η σ)) * p.N k) * p.denom η σ -
        (1 - Real.exp (-(p.u η σ))) * (-p.sumY η σ k)) / p.denom η σ ^ 2) (σ k) := by
    rw [hfun]
    exact hq0
  have hfluxne : p.flux η σ ≠ 0 := (p.flux_pos hu).ne'
  have hfl' : p.flux η (Function.update σ k (σ k)) ≠ 0 := by rwa [hupd]
  have hdiff : DifferentiableAt ℝ (fun s => p.flux η (Function.update σ k s)) (σ k) :=
    hq.differentiableAt
  have hlogd : deriv (fun s => Real.log (p.flux η (Function.update σ k s))) (σ k)
      = deriv (fun s => p.flux η (Function.update σ k s)) (σ k) /
          p.flux η (Function.update σ k (σ k)) :=
    deriv.log hdiff hfl'
  rw [hupd] at hlogd
  have hlogv : deriv (fun s => Real.log (p.flux η (Function.update σ k s))) (σ k)
      = p.orderApp η σ k := (p.hasDerivAt_log_flux_sigma η σ k hu).deriv
  have hderiv : deriv (fun s => p.flux η (Function.update σ k s)) (σ k)
      = p.flux η σ * p.orderApp η σ k := by
    have hdiv : deriv (fun s => p.flux η (Function.update σ k s)) (σ k) /
        p.flux η σ = p.orderApp η σ k := by
      rw [← hlogd, hlogv]
    calc
      deriv (fun s => p.flux η (Function.update σ k s)) (σ k)
          = p.flux η σ *
              (deriv (fun s => p.flux η (Function.update σ k s)) (σ k) / p.flux η σ) := by
            field_simp
      _ = p.flux η σ * p.orderApp η σ k := by rw [hdiv]
  rw [← hderiv, hq.deriv]
  exact hq

/-- **C1, Gibbs formula for the apparent transfer coefficient.** -/
theorem unicyclic_apparentAlpha_gibbs (p : ReactantOrderCycle m q)
    {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    apparentAlpha p.f (fun t => p.flux t σ) η = p.alphaApp η σ := by
  have hlog := p.hasDerivAt_log_flux_eta η σ hu
  have hq := p.hasDerivAt_flux_eta η σ hu
  have hne : p.flux η σ ≠ 0 := (p.flux_pos hu).ne'
  have hdiff : DifferentiableAt ℝ (fun t => p.flux t σ) η := hq.differentiableAt
  have hderivlog : deriv (fun t => Real.log (p.flux t σ)) η
      = deriv (fun t => p.flux t σ) η / p.flux η σ :=
    deriv.log hdiff hne
  unfold apparentAlpha
  rw [← hderivlog, hlog.deriv]
  field_simp [p.f_pos.ne']

/-- **C1, Gibbs formula for the reaction order of reactant `k`.** The reaction order
is expressed through `Chemlib`'s two-argument `reactionOrder` using the slice
`fun c _ => flux η (update σ k (log c))`. -/
theorem unicyclic_reactionOrder_gibbs (p : ReactantOrderCycle m q) (k : Fin q)
    {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) :
    reactionOrder (fun c _ => p.flux η (Function.update σ k (Real.log c)))
        (Real.exp (σ k)) η = p.orderApp η σ k := by
  have hupd : Function.update σ k (Real.log (Real.exp (σ k))) = σ := by
    rw [Real.log_exp]
    exact Function.update_eq_self k σ
  have hfs := p.hasDerivAt_flux_sigma η σ k hu
  have hfs' : HasDerivAt (fun s => p.flux η (Function.update σ k s))
      (p.flux η σ * p.orderApp η σ k) (Real.log (Real.exp (σ k))) := by
    rwa [Real.log_exp]
  have hlogc : HasDerivAt Real.log (Real.exp (σ k))⁻¹ (Real.exp (σ k)) :=
    Real.hasDerivAt_log (Real.exp_pos (σ k)).ne'
  have hcomp := hfs'.comp (Real.exp (σ k)) hlogc
  have hcomp' : HasDerivAt (fun c => p.flux η (Function.update σ k (Real.log c)))
      ((p.flux η σ * p.orderApp η σ k) * (Real.exp (σ k))⁻¹) (Real.exp (σ k)) := by
    simpa only [Function.comp_def] using hcomp
  have hslice : (fun x => (fun c _ => p.flux η (Function.update σ k (Real.log c))) x η)
      = fun c => p.flux η (Function.update σ k (Real.log c)) := rfl
  have hval : p.flux η (Function.update σ k (Real.log (Real.exp (σ k)))) = p.flux η σ := by
    rw [hupd]
  rw [reactionOrder_eq_of_hasDerivAt (u := fun c _ => p.flux η (Function.update σ k (Real.log c)))
    (hslice ▸ hcomp')]
  have hc : Real.exp (σ k) ≠ 0 := (Real.exp_pos _).ne'
  have hfl : p.flux η σ ≠ 0 := (p.flux_pos hu).ne'
  rw [hval]
  field_simp

/-! ### Pointwise slope comparison -/

private theorem rMin_le_ratio (k : Fin q) (i : Fin m) :
    p.rMin k ≤ p.stoich i k / p.n i :=
  Finset.inf'_le (fun i : Fin m => p.stoich i k / p.n i) (Finset.mem_univ i)

private theorem ratio_le_rMax (k : Fin q) (i : Fin m) :
    p.stoich i k / (p.alpha i * p.n i) ≤ p.rMax k :=
  Finset.le_sup' (fun i : Fin m => p.stoich i k / (p.alpha i * p.n i))
    (Finset.mem_univ i)

private theorem rMin_nonneg (hn : ∀ i, 0 < p.n i) (k : Fin q)
    (hν : ∀ i, 0 ≤ p.stoich i k) : 0 ≤ p.rMin k := by
  unfold rMin
  exact Finset.le_inf' Finset.univ_nonempty
    (fun i : Fin m => p.stoich i k / p.n i)
    (fun i _ => div_nonneg (hν i) (hn i).le)

private theorem rMax_nonneg (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k) : 0 ≤ p.rMax k := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
  have hval : 0 ≤ p.stoich i₀ k / (p.alpha i₀ * p.n i₀) :=
    div_nonneg (hν i₀) (mul_pos (hα0 i₀) (hn i₀)).le
  exact hval.trans (p.ratio_le_rMax k i₀)

private theorem slopeY_ge_rMin_slopeX (hn : ∀ i, 0 < p.n i) (_hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k)
    (i j : Fin m) :
    p.rMin k * p.slopeX i j ≤ p.slopeY i j k := by
  have hmin0 : 0 ≤ p.rMin k := p.rMin_nonneg hn k hν
  have hterm_end : p.rMin k * (p.alpha i * p.n i) ≤ p.stoich i k := by
    have h1 : p.rMin k * p.n i ≤ p.stoich i k :=
      (le_div_iff₀ (hn i)).mp (p.rMin_le_ratio k i)
    have h2 : p.rMin k * (p.alpha i * p.n i) ≤ p.rMin k * p.n i := by
      apply mul_le_mul_of_nonneg_left _ hmin0
      nlinarith [hα1 i, hn i]
    linarith
  have hterm_mid : ∀ r : Fin ((i - j).val),
      p.rMin k * p.n (j + (r.val : Fin m)) ≤ p.stoich (j + (r.val : Fin m)) k := by
    intro r
    exact (le_div_iff₀ (hn _)).mp (p.rMin_le_ratio k _)
  calc
    p.rMin k * p.slopeX i j
        = p.rMin k * (p.alpha i * p.n i) +
            p.rMin k * (∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m))) := by
          unfold slopeX
          rw [mul_add]
    _ = p.rMin k * (p.alpha i * p.n i) +
            ∑ r : Fin ((i - j).val), p.rMin k * p.n (j + (r.val : Fin m)) := by
          rw [Finset.mul_sum]
    _ ≤ p.stoich i k +
            ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k :=
          add_le_add hterm_end (Finset.sum_le_sum fun r _ => hterm_mid r)
    _ = p.slopeY i j k := rfl

private theorem slopeY_le_rMax_slopeX (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k)
    (i j : Fin m) :
    p.slopeY i j k ≤ p.rMax k * p.slopeX i j := by
  have hmax0 : 0 ≤ p.rMax k := p.rMax_nonneg hn hα0 k hν
  have hterm_end : p.stoich i k ≤ p.rMax k * (p.alpha i * p.n i) := by
    have hpos : 0 < p.alpha i * p.n i := mul_pos (hα0 i) (hn i)
    exact (div_le_iff₀ hpos).mp (p.ratio_le_rMax k i)
  have hterm_mid : ∀ r : Fin ((i - j).val),
      p.stoich (j + (r.val : Fin m)) k ≤ p.rMax k * p.n (j + (r.val : Fin m)) := by
    intro r
    have hpos : 0 < p.alpha (j + (r.val : Fin m)) * p.n (j + (r.val : Fin m)) :=
      mul_pos (hα0 _) (hn _)
    have h1 := (div_le_iff₀ hpos).mp (p.ratio_le_rMax k _)
    have h2 : p.rMax k * (p.alpha (j + (r.val : Fin m)) * p.n (j + (r.val : Fin m)))
        ≤ p.rMax k * p.n (j + (r.val : Fin m)) := by
      apply mul_le_mul_of_nonneg_left _ hmax0
      nlinarith [hα1 (j + (r.val : Fin m)), hn (j + (r.val : Fin m))]
    linarith
  calc
    p.slopeY i j k
        = p.stoich i k + ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k := rfl
    _ ≤ p.rMax k * (p.alpha i * p.n i) +
            ∑ r : Fin ((i - j).val), p.rMax k * p.n (j + (r.val : Fin m)) :=
          add_le_add hterm_end (Finset.sum_le_sum fun r _ => hterm_mid r)
    _ = p.rMax k * p.slopeX i j := by
          unfold slopeX
          rw [mul_add, Finset.mul_sum]

private theorem rMin_mul_nTotal_le_N (hn : ∀ i, 0 < p.n i) (k : Fin q)
    (_hν : ∀ i, 0 ≤ p.stoich i k) : p.rMin k * p.nTotal ≤ p.N k := by
  have hterm : ∀ i, p.rMin k * p.n i ≤ p.stoich i k := by
    intro i
    exact (le_div_iff₀ (hn i)).mp (p.rMin_le_ratio k i)
  calc
    p.rMin k * p.nTotal
        = ∑ i, p.rMin k * p.n i := by
          unfold nTotal
          rw [Finset.mul_sum]
    _ ≤ ∑ i, p.stoich i k := Finset.sum_le_sum fun i _ => hterm i
    _ = p.N k := rfl

private theorem N_le_rMax_mul_nTotal (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k) :
    p.N k ≤ p.rMax k * p.nTotal := by
  have hmax0 : 0 ≤ p.rMax k := p.rMax_nonneg hn hα0 k hν
  have hterm : ∀ i, p.stoich i k ≤ p.rMax k * p.n i := by
    intro i
    have hpos : 0 < p.alpha i * p.n i := mul_pos (hα0 i) (hn i)
    have h1 := (div_le_iff₀ hpos).mp (p.ratio_le_rMax k i)
    have h2 : p.rMax k * (p.alpha i * p.n i) ≤ p.rMax k * p.n i := by
      apply mul_le_mul_of_nonneg_left _ hmax0
      nlinarith [hα1 i, hn i]
    linarith
  calc
    p.N k = ∑ i, p.stoich i k := rfl
    _ ≤ ∑ i, p.rMax k * p.n i := Finset.sum_le_sum fun i _ => hterm i
    _ = p.rMax k * p.nTotal := by
          unfold nTotal
          rw [Finset.mul_sum]

/-! ### Weighted-average versions of the pointwise comparison -/

omit [NeZero m] in
private theorem double_weighted_le {w X Y : Fin m → Fin m → ℝ} {c : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i j, c * X i j ≤ Y i j) :
    c * (∑ i, ∑ j, w i j * X i j) ≤ ∑ i, ∑ j, w i j * Y i j := by
  calc
    c * (∑ i, ∑ j, w i j * X i j)
        = ∑ i, ∑ j, w i j * (c * X i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ i, ∑ j, w i j * Y i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h i j) (hw i j)

omit [NeZero m] in
private theorem double_le_weighted {w X Y : Fin m → Fin m → ℝ} {c : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i j, Y i j ≤ c * X i j) :
    ∑ i, ∑ j, w i j * Y i j ≤ c * (∑ i, ∑ j, w i j * X i j) := by
  calc
    ∑ i, ∑ j, w i j * Y i j
        ≤ ∑ i, ∑ j, w i j * (c * X i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h i j) (hw i j)
    _ = c * (∑ i, ∑ j, w i j * X i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- **C1 main theorem: reaction-order / transfer-coefficient rigidity.**
For every unicyclic mechanism with arbitrary unknown rate constants, positive
electron counts, transfer coefficients in `(0, 1]` and nonnegative stoichiometry,
the reaction order `p_k` and the apparent transfer coefficient `α_app` satisfy
`r_-^{(k)} α_app ≤ p_k ≤ r_+^{(k)} α_app` on the domain `u > 0` (including all
reverse steps and the near-equilibrium regime). -/
theorem unicyclic_order_alpha_coupling (p : ReactantOrderCycle m q) (k : Fin q)
    {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ)
    (hn : ∀ i, 0 < p.n i)
    (hα : ∀ i, 0 < p.alpha i ∧ p.alpha i ≤ 1)
    (hν : ∀ i, 0 ≤ p.stoich i k) :
    p.rMin k * apparentAlpha p.f (fun t => p.flux t σ) η ≤
        reactionOrder (fun c _ => p.flux η (Function.update σ k (Real.log c)))
          (Real.exp (σ k)) η ∧
      reactionOrder (fun c _ => p.flux η (Function.update σ k (Real.log c)))
          (Real.exp (σ k)) η ≤
        p.rMax k * apparentAlpha p.f (fun t => p.flux t σ) η := by
  rw [p.unicyclic_apparentAlpha_gibbs hu, p.unicyclic_reactionOrder_gibbs k hu]
  have hw : ∀ i j, 0 ≤ p.gibbsWeight η σ i j :=
    fun i j => (p.gibbsWeight_pos η σ i j).le
  have hEpos : 0 < 1 / (Real.exp (p.u η σ) - 1) := by
    have := p.exp_pole_pos hu
    exact div_pos one_pos this
  constructor
  · have hN := p.rMin_mul_nTotal_le_N hn k hν
    have hY := p.slopeY_ge_rMin_slopeX hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hsum := double_weighted_le (m := m) (w := fun i j => p.gibbsWeight η σ i j)
      (X := fun i j => p.slopeX i j) (Y := fun i j => p.slopeY i j k)
      (c := p.rMin k) hw (fun i j => hY i j)
    unfold alphaApp orderApp
    calc
      p.rMin k * ((1 / (Real.exp (p.u η σ) - 1)) * p.nTotal +
            ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j)
          = (1 / (Real.exp (p.u η σ) - 1)) * (p.rMin k * p.nTotal) +
              p.rMin k * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
            ring
      _ ≤ (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k :=
            add_le_add (mul_le_mul_of_nonneg_left hN hEpos.le) hsum
      _ = (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k := rfl
  · have hN := p.N_le_rMax_mul_nTotal hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hY := p.slopeY_le_rMax_slopeX hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hsum := double_le_weighted (m := m) (w := fun i j => p.gibbsWeight η σ i j)
      (X := fun i j => p.slopeX i j) (Y := fun i j => p.slopeY i j k)
      (c := p.rMax k) hw (fun i j => hY i j)
    unfold alphaApp orderApp
    calc
      (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
            ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k
          ≤ (1 / (Real.exp (p.u η σ) - 1)) * (p.rMax k * p.nTotal) +
              p.rMax k * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) :=
            add_le_add (mul_le_mul_of_nonneg_left hN hEpos.le) hsum
      _ = p.rMax k * ((1 / (Real.exp (p.u η σ) - 1)) * p.nTotal +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
            ring

/-- **C1 equality case.** When `ν i k / n i` is a constant `c` and every transfer
coefficient equals `1`, the two-sided bound collapses to `p_k = c * α_app`. -/
theorem unicyclic_order_alpha_eq_of_const_ratio (p : ReactantOrderCycle m q) (k : Fin q)
    (c : ℝ) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ)
    (_hn : ∀ i, 0 < p.n i)
    (hα : ∀ i, p.alpha i = 1)
    (hν : ∀ i, p.stoich i k = c * p.n i) :
    reactionOrder (fun c' _ => p.flux η (Function.update σ k (Real.log c')))
        (Real.exp (σ k)) η = c * apparentAlpha p.f (fun t => p.flux t σ) η := by
  rw [p.unicyclic_reactionOrder_gibbs k hu, p.unicyclic_apparentAlpha_gibbs hu]
  have hN : p.N k = c * p.nTotal := by
    unfold N nTotal
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hν i
  have hY : ∀ i j, p.slopeY i j k = c * p.slopeX i j := by
    intro i j
    unfold slopeY slopeX
    rw [hα i]
    have hsum : ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k =
        c * ∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hν _
    rw [hν i, hsum]
    ring
  unfold orderApp alphaApp
  rw [hN]
  have hsumY : ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k =
      c * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
    simp only [hY]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsumY]
  ring

end ReactantOrderCycle

end

end Conjectures.MechanismFalsification.ReactantOrders
