import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices4 : List (Fin 138) :=
  [37, 40, 55] ++
  [77, 80, 91] ++
  [102, 105, 113] ++
  [118, 122, 130]

theorem mixed_4 : ∀ i ∈ indices4, twoCheck i = true := by
  unfold indices4
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
