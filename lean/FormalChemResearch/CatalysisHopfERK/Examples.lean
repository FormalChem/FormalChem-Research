module

public import FormalChemResearch.CatalysisHopfERK.Channels

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

abbrev V := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

theorem column {n m : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin m))
    (k : Rates (Fin m)) (x : V) (i j : Fin 3) :
    massActionJac N k x i j =
      deriv (fun t : ℝ => N.massActionVF k (x+t • Pi.single j 1) i) 0 := by
  let v : V := Pi.single j 1
  have a : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have b := (differentiable_field N k x).hasFDerivAt.comp_hasDerivAt_of_eq 0 a
    (by simp : x = x + (0 : ℝ) • v)
  exact ((hasDerivAt_pi.mp b i).deriv).symm

/-- Keep the forward and reverse endpoints shared. Truncating the last index
retains the surviving channels in their original order. -/
def truncate {n m : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin (m+1))) :
    ReactionNetwork (Fin 3) (Fin n) (Fin m) where
  complexVec := N.complexVec
  source i := N.source i.castSucc
  target i := N.target i.castSucc

def withReverse {m : ℕ} (k : Rates (Fin m)) (r : ℝ) : Rates (Fin (m+1)) :=
  Fin.lastCases r k

theorem truncate_field {m n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin (m+1)))
    (k : Rates (Fin m)) : (truncate N).massActionVF k = N.massActionVF (withReverse k 0) := by
  funext x
  rw [ReactionNetwork.massActionVF_eq_sum, ReactionNetwork.massActionVF_eq_sum,Fin.sum_univ_castSucc]
  simp [withReverse]
  rfl

theorem truncate_matrix {m n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin (m+1)))
    (k : Rates (Fin m)) (x : V) :
    massActionJac (truncate N) k x = massActionJac N (withReverse k 0) x := by
  simp only [massActionJac,truncate_field]

def complex3 (a b : ℕ) : Fin 3 → ℕ := ![a,b,0]


def net4 : ReactionNetwork (Fin 3) (Fin 5) (Fin 4) where
  complexVec := ![![0,0,1], complex3 2 5, complex3 1 2, complex3 3 6, complex3 0 1]
  source := ![1, 0, 2, 0]
  target := ![3, 4, 0, 2]

def net5 : ReactionNetwork (Fin 3) (Fin 7) (Fin 5) where
  complexVec := ![![0,0,1], complex3 0 2, complex3 1 2, complex3 1 1, complex3 0 3, complex3 2 0, complex3 0 1]
  source := ![1, 2, 0, 3, 0]
  target := ![4, 5, 6, 0, 3]

def netLV : ReactionNetwork (Fin 3) (Fin 7) (Fin 5) where
  complexVec := ![![0,0,1], complex3 1 0, complex3 1 1, complex3 0 1, complex3 2 0, complex3 0 2, complex3 0 0]
  source := ![1, 2, 0, 3, 0]
  target := ![4, 5, 6, 0, 3]

end CatalysisHopfERK.FeliuKaihnsa
