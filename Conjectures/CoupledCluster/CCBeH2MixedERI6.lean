import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices6 : List (Fin 138) :=
  [95, 98, 103] ++
  [106, 108, 109] ++
  [115, 126, 131, 133]

theorem mixed_6 : ∀ i ∈ indices6, twoCheck i = true := by
  unfold indices6
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
