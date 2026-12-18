import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices7 : List (Fin 138) :=
  [63, 66, 71, 73, 86] ++
  [96, 99, 110] ++
  [117, 120, 127, 135]

theorem mixed_7 : ∀ i ∈ indices7, twoCheck i = true := by
  unfold indices7
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
