import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices2 : List (Fin 138) :=
  [15, 17, 20, 26] ++
  [27, 29, 45] ++
  [46, 47, 58] ++
  [18, 21, 28, 30, 48]

theorem mixed_2 : ∀ i ∈ indices2, twoCheck i = true := by
  unfold indices2
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
