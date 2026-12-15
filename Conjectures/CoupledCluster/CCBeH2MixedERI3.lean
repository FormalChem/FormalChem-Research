import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices3 : List (Fin 138) :=
  [32, 33, 50] ++
  [35, 38, 41, 52] ++
  [34, 36, 39] ++
  [51, 53, 54]

theorem mixed_3 : ∀ i ∈ indices3, twoCheck i = true := by
  unfold indices3
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
