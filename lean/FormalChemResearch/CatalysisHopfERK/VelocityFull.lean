module

public import FormalChemResearch.CatalysisHopfERK.Network

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

theorem velocityFull (k : Rates (Fin 18)) (x : State) :
    erkFullNet.massActionVF k x =
      ![-k 0 * x 0 * x 1 + k 1 * x 10 + k 9 * x 4 + k 17 * x 5,
        -k 0 * x 0 * x 1 + k 1 * x 10 + k 3 * x 6 + -k 4 * x 8 * x 1 + k 5 * x 6 + k 12 * x 7 + -k 13 * x 9 * x 1 + k 14 * x 7,
        -k 6 * x 11 * x 2 + k 7 * x 3 + k 9 * x 4 + -k 10 * x 9 * x 2 + k 11 * x 4 + -k 15 * x 8 * x 2 + k 16 * x 5 + k 17 * x 5,
        k 6 * x 11 * x 2 + -k 7 * x 3 + -k 8 * x 3,
        k 8 * x 3 + -k 9 * x 4 + k 10 * x 9 * x 2 + -k 11 * x 4,
        k 15 * x 8 * x 2 + -k 16 * x 5 + -k 17 * x 5,
        k 2 * x 10 + -k 3 * x 6 + k 4 * x 8 * x 1 + -k 5 * x 6,
        -k 12 * x 7 + k 13 * x 9 * x 1 + -k 14 * x 7,
        -k 4 * x 8 * x 1 + k 5 * x 6 + -k 15 * x 8 * x 2 + k 16 * x 5,
        -k 10 * x 9 * x 2 + k 11 * x 4 + k 12 * x 7 + -k 13 * x 9 * x 1,
        k 0 * x 0 * x 1 + -k 1 * x 10 + -k 2 * x 10,
        k 3 * x 6 + -k 6 * x 11 * x 2 + k 7 * x 3 + k 14 * x 7] := by
  funext i
  rw [ReactionNetwork.massActionVF_apply]
  simp only [Fin.sum_univ_succ, monomial, Fin.prod_univ_succ,
    ReactionNetwork.rxnVec, erkFullNet, complexes]
  fin_cases i <;> norm_num <;> ring

end CatalysisHopfERK.ERK
