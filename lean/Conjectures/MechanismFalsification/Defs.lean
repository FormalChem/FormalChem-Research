import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic
import Conjectures.ElectrocatalysisGlobalLimits.Core

/-!
# Definitions for mechanism falsification from macroscopic polarization curves

`ReactantCycleParams` is a multi-reactant generalization of the unicyclic kinetic
description in `Conjectures.ElectrocatalysisGlobalLimits.Core`.  The logarithmic
kinetic kernel is `logFluxKernel`, a function of overpotential `η` and surface
log-concentrations `σ : Fin q → ℝ`.
-/

namespace Conjectures.MechanismFalsification

open scoped BigOperators Fin.NatCast

noncomputable section

/-- A logarithmic kinetic flux kernel `G : ℝ → (Fin q → ℝ) → ℝ`. -/
abbrev LogFluxKernel (q : ℕ) := ℝ → (Fin q → ℝ) → ℝ

/-- Parameters of a unicyclic multi-reactant mechanism.

`stoich i k` is the stoichiometric order of reactant `k` in step `i`; `prefactor i`
is the forward pre-exponential factor of step `i`.  The structure is independent of
`UnicyclicECatParams` (whose prefactor field is called `ν`). -/
structure ReactantCycleParams (m q : ℕ) [NeZero m] where
  G0 : Fin m → ℝ
  Ea : Fin m → ℝ
  alpha : Fin m → ℝ
  prefactor : Fin m → ℝ
  n : Fin m → ℝ
  stoich : Fin m → Fin q → ℝ
  beta : ℝ
  f : ℝ
  prefactor_pos : ∀ i, 0 < prefactor i
  beta_pos : 0 < beta
  f_pos : 0 < f
  n_nonneg : ∀ i, 0 ≤ n i
  n_total_pos : 0 < ∑ i, n i
  stoich_nonneg : ∀ i k, 0 ≤ stoich i k

namespace ReactantCycleParams

variable {m q : ℕ} [NeZero m] (p : ReactantCycleParams m q)

/-- Total stoichiometric order of reactant `k`. -/
def N (k : Fin q) : ℝ := ∑ i, p.stoich i k

/-- Total electron count of the cycle. -/
def nTotal : ℝ := ∑ i, p.n i

/-- Net dimensionless driving force `u = n_tot f η + Σ_k N_k σ_k`. -/
def u (η : ℝ) (σ : Fin q → ℝ) : ℝ := p.nTotal * p.f * η + ∑ k, p.N k * σ k

/-- Cyclic distance between states, matching `Core.cyclicDist`. -/
def cyclicDist (j i : Fin m) : ℕ :=
  Conjectures.ElectrocatalysisGlobalLimits.cyclicDist j i

/-- Free-energy difference of step `i`. -/
def dG0 (i : Fin m) : ℝ := p.G0 (i + 1) - p.G0 i

/-- Cumulative electron count from state `j` to state `i`. -/
def cumElec (j i : Fin m) : ℝ :=
  ∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m))

/-- Potential coefficient of the Christiansen term `(i, j)`. -/
def slopeX (i j : Fin m) : ℝ := p.cumElec j i + p.alpha i * p.n i

/-- Reactant coefficient of the Christiansen term `(i, j)`. -/
def slopeY (i j : Fin m) (k : Fin q) : ℝ :=
  p.stoich i k + ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k

/-- Constant part of the Christiansen term; generalizes `Core.logTerm0` by
replacing the prefactor `ν` with `prefactor` (the remaining terms coincide). -/
def logTerm0 (i j : Fin m) : ℝ :=
  -Real.log (p.prefactor i) +
    p.beta * (p.Ea i + (1 - p.alpha i) * p.G0 i + p.alpha i * p.G0 (i + 1) - p.G0 j)

/-- Exponential summand of the Christiansen denominator at `(η, σ)`. -/
def termExp (η : ℝ) (σ : Fin q → ℝ) (i j : Fin m) : ℝ :=
  Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η - ∑ k, p.slopeY i j k * σ k)

/-- Christiansen denominator at `(η, σ)`. -/
def denom (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, p.termExp η σ i j

theorem denom_pos (η : ℝ) (σ : Fin q → ℝ) : 0 < p.denom η σ := by
  unfold denom termExp
  apply Finset.sum_pos
  · intro i _
    apply Finset.sum_pos
    · intro j _; exact Real.exp_pos _
    · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

/-- Steady unicyclic flux at `(η, σ)`. -/
def fluxAt (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  (1 - Real.exp (-(p.u η σ))) / p.denom η σ

theorem fluxAt_pos {η : ℝ} {σ : Fin q → ℝ} (hu : 0 < p.u η σ) : 0 < p.fluxAt η σ := by
  rw [fluxAt]
  apply div_pos _ (p.denom_pos η σ)
  have h : Real.exp (-(p.u η σ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  linarith

/-- Logarithmic kinetic flux kernel associated to the parameter set. -/
def logFluxKernel : LogFluxKernel q := fun η σ => Real.log (p.fluxAt η σ)

theorem N_nonneg (k : Fin q) : 0 ≤ p.N k :=
  Finset.sum_nonneg fun i _ => p.stoich_nonneg i k

theorem nTotal_pos : 0 < p.nTotal := by
  simpa [nTotal] using p.n_total_pos

theorem slopeY_nonneg (i j : Fin m) (k : Fin q) : 0 ≤ p.slopeY i j k := by
  unfold slopeY
  have h1 : 0 ≤ ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k :=
    Finset.sum_nonneg fun r _ => p.stoich_nonneg _ _
  linarith [p.stoich_nonneg i k]

end ReactantCycleParams

section DerivativeDefs

variable {q : ℕ}

/-- Partial derivative of `G` with respect to `η`. -/
def partialEta (G : LogFluxKernel q) (η : ℝ) (σ : Fin q → ℝ) : ℝ :=
  deriv (fun t => G t σ) η

/-- Partial derivative of `G` with respect to `σ_k`. -/
def partialSigma (G : LogFluxKernel q) (η : ℝ) (σ : Fin q → ℝ) (k : Fin q) : ℝ :=
  deriv (fun x => G η (Function.update σ k x)) (σ k)

/-- Second directional derivative of `G` along `v = (v₀, v₁, …, v_q)`.

This is the curvature of the line `s ↦ (η + s v₀, σ + s v_{·})` at `s = 0`. -/
def hessianQuad (G : LogFluxKernel q) (η : ℝ) (σ : Fin q → ℝ)
    (v : Fin (q + 1) → ℝ) : ℝ :=
  deriv (fun t => deriv (fun s =>
    G (η + s * v 0) (σ + fun k => s * v k.succ)) t) 0

/-- Standard coordinate direction `e_a : Fin (q + 1) → ℝ`. -/
def standardDir {q : ℕ} (a : Fin (q + 1)) : Fin (q + 1) → ℝ :=
  fun i => if i = a then 1 else 0

/-- Hessian matrix of `G` in the `(η, σ)` coordinates, defined by polarizing the
second directional derivative.  Off-diagonal entries are genuine mixed terms:
`H a b = (1/2) (Q(e_a + e_b) - Q(e_a) - Q(e_b))` for `a ≠ b`. -/
def hessian (G : LogFluxKernel q) (η : ℝ) (σ : Fin q → ℝ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b =>
    if a = b then hessianQuad G η σ (standardDir a)
    else (1 / 2) * (hessianQuad G η σ (standardDir a + standardDir b)
      - hessianQuad G η σ (standardDir a)
      - hessianQuad G η σ (standardDir b))

/-- Quadratic form `vᵀ H v` of the parameter Hessian matrix. -/
def hessianForm (G : LogFluxKernel q) (η : ℝ) (σ : Fin q → ℝ)
    (v : Fin (q + 1) → ℝ) : ℝ :=
  ∑ a, ∑ b, v a * hessian G η σ a b * v b

end DerivativeDefs

end

end Conjectures.MechanismFalsification
