import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase6QmALT

open scoped MatrixOrder ComplexOrder Matrix
open Matrix
noncomputable section
variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Uni (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

def inBasis (U : Uni d) : Mat d ≃⋆ₐ[ℂ] Mat d :=
  Unitary.conjStarAlgAut ℂ (Mat d) (star U)

lemma inBasis_inj (U : Uni d) : Function.Injective (inBasis U) := (inBasis U).injective

lemma inBasis_apply (U : Uni d) (X : Mat d) :
    inBasis U X = (U : Mat d)ᴴ * X * (U : Mat d) := by
  simp [inBasis, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

lemma unitary_left (U : Uni d) : (U : Mat d)ᴴ * (U : Mat d) = 1 := U.property.1
lemma unitary_right (U : Uni d) : (U : Mat d) * (U : Mat d)ᴴ = 1 := U.property.2

lemma trace_inBasis (U : Uni d) (X : Mat d) :
    (inBasis U X).trace = X.trace := by
  rw [inBasis_apply, trace_mul_cycle, unitary_right, one_mul]

lemma inBasis_hermitian (U : Uni d) {X : Mat d} (h : X.IsHermitian) :
    (inBasis U X).IsHermitian := by
  rw [inBasis_apply]
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

def spectralSum (U : Uni d) (x : Fin d → ℂ) : Mat d :=
  (U : Mat d) * diagonal x * (U : Mat d)ᴴ

lemma inBasis_spectralSum (U : Uni d) (x : Fin d → ℂ) :
    inBasis U (spectralSum U x) = diagonal x := by
  rw [inBasis_apply, spectralSum, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_left,
    one_mul, Matrix.mul_assoc, unitary_left, mul_one]

lemma diagonalize {X : Mat d} (h : X.IsHermitian) :
    inBasis h.eigenvectorUnitary X = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
  h.conjStarAlgAut_star_eigenvectorUnitary

lemma decompose {X : Mat d} (h : X.IsHermitian) :
    spectralSum h.eigenvectorUnitary (fun i => (h.eigenvalues i : ℂ)) = X :=
  (inBasis h.eigenvectorUnitary).injective ((inBasis_spectralSum _ _).trans (diagonalize h).symm)

lemma trace_pow {X : Mat d} (h : X.IsHermitian) (m : ℕ) :
    (X ^ m).trace = ∑ i, (h.eigenvalues i : ℂ) ^ m := by
  rw [← trace_inBasis h.eigenvectorUnitary, map_pow, diagonalize h, diagonal_pow, trace_diagonal]
  rfl

end
end RefinedBMV.Phase6QmALT
