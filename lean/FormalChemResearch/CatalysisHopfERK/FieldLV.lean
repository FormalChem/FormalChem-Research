module

public import FormalChemResearch.CatalysisHopfERK.Examples

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

theorem fieldLV (k : Rates (Fin 5)) (x : V) :
    netLV.massActionVF k x =
      ![k 0 * x 0 - k 1 * x 0 * x 1, k 1 * x 0 * x 1 - k 3 * x 1 + k 4 * x 2, -k 2 * x 2 + k 3 * x 1 - k 4 * x 2] := by
  funext i
  rw [ReactionNetwork.massActionVF_apply]
  fin_cases i <;> norm_num [netLV,complex3,Chemlib.Kinetics.monomial,Fin.sum_univ_succ,
    Fin.prod_univ_succ,ReactionNetwork.rxnVec] <;> ring

theorem jacLV (k : Rates (Fin 5)) (x : V) :
    massActionJac netLV k x =
      Matrix.of ![![k 0 - k 1 * x 1, -k 1 * x 0, 0],
        ![k 1 * x 1, k 1 * x 0 - k 3, k 4],
        ![0, k 3, -k 2 - k 4]] := by
  ext i j
  rw [column]
  fin_cases i <;> fin_cases j <;>
    norm_num [fieldLV,Pi.single_apply] <;>
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_sub]

end CatalysisHopfERK.FeliuKaihnsa
