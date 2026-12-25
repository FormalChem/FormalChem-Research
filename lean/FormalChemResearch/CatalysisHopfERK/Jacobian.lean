module

public import FormalChemResearch.CatalysisHopfERK.Kinetics
public import FormalChemResearch.CatalysisHopfERK.Conservation
public import FormalChemResearch.CatalysisHopfERK.Channels
public import FormalChemResearch.CatalysisHopfERK.Spectrum

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

abbrev Nine := Fin 9
abbrev Block := Matrix Nine Nine ℝ

/-- The last nine species are independent coordinates on each affine class. -/
def directions : Nine → State :=
  ![![-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![-1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

theorem tangent (j : Nine) : directions j ∈ erkFullNet.stoichSubspace ∧
    directions j ∈ erkKonZeroNet.stoichSubspace := by
  have h : totals (directions j) = totals 0 := by
    fin_cases j <;> norm_num [totals, directions]
  simpa using And.intro (compatFull _ _ h) (compatKonZero _ _ h)

def reducedJacMat {n : ℕ} (N : ReactionNetwork (Fin 12) (Fin 14) (Fin n))
    (k : Rates (Fin n)) (x : State) : Block :=
  Matrix.of fun i j => deriv (fun t : ℝ =>
    N.massActionVF k (x + t • directions j) (Fin.ofNat 12 (i.val + 3))) 0

def entries (k : Rates (Fin 18)) (x : State) : Block :=
  Matrix.of ![![-k 6 * x 11 - k 7 - k 8, -k 6 * x 11, -k 6 * x 11, 0, 0, 0, 0, 0, k 6 * x 2],
    ![-k 10 * x 9 + k 8, -k 10 * x 9 - k 11 - k 9, -k 10 * x 9, 0, 0, 0, k 10 * x 2, 0, 0],
    ![-k 15 * x 8, -k 15 * x 8, -k 15 * x 8 - k 16 - k 17, 0, 0, k 15 * x 2, 0, 0, 0],
    ![0, 0, 0, -k 3 - k 4 * x 8 - k 5, -k 4 * x 8, k 4 * x 1, 0, k 2 - k 4 * x 8, 0],
    ![0, 0, 0, -k 13 * x 9, -k 12 - k 13 * x 9 - k 14, 0, k 13 * x 1, -k 13 * x 9, 0],
    ![k 15 * x 8, k 15 * x 8, k 15 * x 8 + k 16, k 4 * x 8 + k 5, k 4 * x 8, -k 15 * x 2 - k 4 * x 1, 0, k 4 * x 8, 0],
    ![k 10 * x 9, k 10 * x 9 + k 11, k 10 * x 9, k 13 * x 9, k 12 + k 13 * x 9, 0, -k 10 * x 2 - k 13 * x 1, k 13 * x 9, 0],
    ![-k 0 * x 1, -k 0 * x 1, -k 0 * x 1, -k 0 * x 0 - k 0 * x 1, -k 0 * x 0 - k 0 * x 1, -k 0 * x 1, -k 0 * x 1, -k 0 * x 0 - k 0 * x 1 - k 1 - k 2, -k 0 * x 1],
    ![k 6 * x 11 + k 7, k 6 * x 11, k 6 * x 11, k 3, k 14, 0, 0, 0, -k 6 * x 2]]

theorem reduced_full (k : Rates (Fin 18)) (x : State) :
    reducedJacMat erkFullNet k x = entries k x := by
  ext i j
  simp only [reducedJacMat, Matrix.of_apply, velocityFull, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> norm_num [entries, Fin.ofNat] <;>
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_mul, deriv_const', deriv_id''] <;>
    fin_cases j <;> norm_num [directions] <;> ring

theorem reduced_deleted (k : Rates (Fin 17)) (x : State) :
    reducedJacMat erkKonZeroNet k x = entries (insertZero k) x := by
  rw [← reduced_full]
  simp only [reducedJacMat, delete_rebinding]

def IsHurwitzStable {n : ℕ} (N : ReactionNetwork (Fin 12) (Fin 14) (Fin n))
    (k : Rates (Fin n)) (x : State) : Prop :=
  N.IsPosEquilibrium k x ∧
  ∀ z : ℂ, ((reducedJacMat N k x).map Complex.ofReal).charpoly.IsRoot z → z.re < 0

end CatalysisHopfERK.ERK
