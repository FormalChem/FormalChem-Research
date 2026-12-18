import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

def indices5 : List (Fin 138) :=
  [60, 62, 65, 69] ++
  [70, 72, 75, 78] ++
  [81, 83, 84, 85] ++
  [88, 93]

theorem mixed_5 : ∀ i ∈ indices5, twoCheck i = true := by
  unfold indices5
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
