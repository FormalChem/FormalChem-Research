module

public import FormalChemResearch.CatalysisHopfERK.Examples

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

theorem field5 (k : Rates (Fin 5)) (x : V) :
    net5.massActionVF k x =
      ![k 1 * x 0 * x 1^2 - k 3 * x 0 * x 1 + k 4 * x 2, k 0 * x 1^2 - 2 * k 1 * x 0 * x 1^2 + k 2 * x 2 - k 3 * x 0 * x 1 + k 4 * x 2, -k 2 * x 2 + k 3 * x 0 * x 1 - k 4 * x 2] := by
  funext i
  rw [ReactionNetwork.massActionVF_apply]
  fin_cases i <;> norm_num [net5,complex3,Chemlib.Kinetics.monomial,Fin.sum_univ_succ,
    Fin.prod_univ_succ,ReactionNetwork.rxnVec] <;> ring

theorem jac5 (k : Rates (Fin 5)) (x : V) :
    massActionJac net5 k x =
      Matrix.of ![![k 1 * x 1^2 - k 3 * x 1, 2 * k 1 * x 0 * x 1 - k 3 * x 0, k 4],
        ![-2 * k 1 * x 1^2 - k 3 * x 1, 2 * k 0 * x 1 - 4 * k 1 * x 0 * x 1 - k 3 * x 0, k 2 + k 4],
        ![k 3 * x 1, k 3 * x 0, -k 2 - k 4]] := by
  ext i j
  rw [column]
  fin_cases i <;> fin_cases j <;>
    norm_num [field5,Pi.single_apply] <;>
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_sub,deriv_fun_pow] <;> ring

end CatalysisHopfERK.FeliuKaihnsa
