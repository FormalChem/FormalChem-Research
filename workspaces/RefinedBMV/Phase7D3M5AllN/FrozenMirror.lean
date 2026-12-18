import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Narrow-import frozen mirror of the nine core definitions

Verbatim same-source copies of the nine frozen declarations `wordProd`,
`wordSum`, `wordAvg`, `ConjectureE`, `compositions`, `kappaKernel`,
`deltaKernel`, `pathWeight` from `lean/Foundation.lean` and `ConjectureL`
from `lean/ArakiLiebThirring.lean`, re-elaborated against the 21-line narrow
Mathlib import set. `SpecDefeq.lean` proves each copy kernel-definitionally
equal (`rfl`) to the frozen declaration.

The bodies below are copied character for character from the frozen sources.
No rewriting of any kind is permitted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3.Mirror

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

noncomputable section

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def wordProd (A B : Mat) {p : ℕ} (S : Finset (Fin p)) : Mat :=
  ((List.finRange p).map (fun i => if i ∈ S then B else A)).prod

def wordSum (n m : ℕ) (A B : Mat) : Mat :=
  ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd A B S

def wordAvg (n m : ℕ) (A B : Mat) : ℂ :=
  (Nat.choose (n + m) m : ℂ)⁻¹ * (wordSum n m A B).trace

/-- Hägele's inequality (E), used for positive multiplicity `m`. -/
def ConjectureE (d n m : ℕ) : Prop :=
  ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.PosSemidef → B.PosSemidef →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

def compositions (n m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (n + 1))).filter (fun c => ∑ j, c j = n)

def kappaKernel (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ((compositions n m).card : ℝ)⁻¹ * ∑ c ∈ compositions n m, ∏ j, x j ^ c j

def deltaKernel (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  kappaKernel n m x - (∏ j, x j) ^ ((n : ℝ) / m)

def pathWeight {m : ℕ} (B : Mat) (p : Fin m → Fin d) : ℂ :=
  ∏ j, B (p j) (p ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)

end
end RefinedBMV.Phase5R3.Mirror

namespace RefinedBMV.Phase5R3.Mirror

open Matrix NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace

noncomputable section

variable {d n m : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def ConjectureL (d n m : ℕ) : Prop :=
  ∀ α β : Matrix (Fin d) (Fin d) ℂ,
    α.IsHermitian → β.IsHermitian →
    ((exp ((n : ℂ) • α + (m : ℂ) • β)).trace).re ≤
      (wordAvg n m (exp α) (exp β)).re

end
end RefinedBMV.Phase5R3.Mirror
