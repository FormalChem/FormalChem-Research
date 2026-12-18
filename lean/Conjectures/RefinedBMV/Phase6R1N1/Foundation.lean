import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Definitions from RefinedBMV/lean/Foundation.lean.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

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

end

namespace Phase6R1N1
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

open NormedSpace
variable {d : ℕ}

def coeff (m : ℕ) (H B : Mat d) : ℝ :=
  iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0

end
end Phase6R1N1
end RefinedBMV
