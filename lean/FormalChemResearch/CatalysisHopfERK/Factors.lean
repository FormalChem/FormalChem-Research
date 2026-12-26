module

public import FormalChemResearch.CatalysisHopfERK.Examples

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

def mono2 (a b : ℝ) : ℝ[X] := X^2 + C a*X + C b
def mono3 (a b c : ℝ) : ℝ[X] := X^3 + C a*X^2 + C b*X + C c

def hurwitz2 (p : ℝ[X]) := p.coeff 2*p.coeff 1 - p.coeff 0

theorem cubic_hurwitz (a b c : ℝ) : hurwitz2 (mono3 a b c) = a*b-c := by
  simp [hurwitz2,mono3,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

theorem cubic (J : M3) :
    J.charpoly = mono3 (-(J 0 0 + J 1 1 + J 2 2))
      (J 0 0*J 1 1 + J 0 0*J 2 2 + J 1 1*J 2 2 -
       J 0 1*J 1 0 - J 1 2*J 2 1 - J 0 2*J 2 0) (-J.det) := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three,mono3]
  ring

def leaf (J : M3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => J i.castSucc j.castSucc + (if j = 0 then 1 else -1)*J i.castSucc 2

theorem leaf_action (J : M3) (v : Fin 2 → ℝ) (i : Fin 2) :
    (leaf J *ᵥ v) i = (J *ᵥ ![v 0,v 1,v 0-v 1]) i.castSucc := by
  simp [leaf,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem leaf_char (J : M3) : (leaf J).charpoly = mono2 (-(leaf J).trace) (leaf J).det := by
  rw [Matrix.charpoly_fin_two]
  simp [mono2]
  ring

open Filter Topology

/-- A simple pair is encoded by its real quadratic factor. The remaining factor
is constant in rank two or a real linear factor with nonzero root in rank three. -/
structure Crossing {r n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin r))
    (reduce : M3 → ℝ[X]) (k : ℝ → Rates (Fin r)) (x : ℝ → V)
    (a b : ℝ → ℝ) (speed : ℝ) : Prop where
  base : a 1 = 0
  unit : b 1 = 1
  transverse : HasDerivAt a speed 1
  nonzero : speed ≠ 0
  smooth : DifferentiableAt ℝ x 1 ∧ DifferentiableAt ℝ k 1 ∧ DifferentiableAt ℝ b 1
  family : ∀ᶠ m in 𝓝 (1 : ℝ), PosRates (k m) ∧ N.IsPosEquilibrium (k m) (x m) ∧
    b m > (a m)^2 ∧ ∃ q : ℝ[X], (q = 1 ∨ ∃ d : ℝ, d ≠ 0 ∧ q = X-C d) ∧
      reduce (massActionJac N (k m) (x m)) = q * mono2 (-2*a m) (b m)

end CatalysisHopfERK.FeliuKaihnsa
