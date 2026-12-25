module

public import FormalChemResearch.CatalysisHopfERK.Examples

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

theorem field4 (k : Rates (Fin 4)) (x : V) :
    net4.massActionVF k x =
      ![k 0 * x 0^2 * x 1^5 - k 2 * x 0 * x 1^2 + k 3 * x 2, k 0 * x 0^2 * x 1^5 + k 1 * x 2 - 2 * k 2 * x 0 * x 1^2 + 2 * k 3 * x 2, -k 1 * x 2 + k 2 * x 0 * x 1^2 - k 3 * x 2] := by
  funext i
  rw [ReactionNetwork.massActionVF_apply]
  fin_cases i <;> norm_num [net4,complex3,Chemlib.Kinetics.monomial,Fin.sum_univ_succ,
    Fin.prod_univ_succ,ReactionNetwork.rxnVec] <;> ring

theorem jac4 (k : Rates (Fin 4)) (x : V) :
    massActionJac net4 k x =
      Matrix.of ![![2 * k 0 * x 0 * x 1^5 - k 2 * x 1^2, 5 * k 0 * x 0^2 * x 1^4 - 2 * k 2 * x 0 * x 1, k 3],
        ![2 * k 0 * x 0 * x 1^5 - 2 * k 2 * x 1^2, 5 * k 0 * x 0^2 * x 1^4 - 4 * k 2 * x 0 * x 1, k 1 + 2 * k 3],
        ![k 2 * x 1^2, 2 * k 2 * x 0 * x 1, -k 1 - k 3]] := by
  ext i j
  rw [column]
  fin_cases i <;> fin_cases j <;>
    norm_num [field4,Pi.single_apply] <;>
    simp (disch := fun_prop) [deriv_fun_add,deriv_fun_mul,deriv_fun_sub,deriv_fun_pow] <;> ring_nf <;> simp

end CatalysisHopfERK.FeliuKaihnsa
