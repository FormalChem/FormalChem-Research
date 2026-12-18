import Conjectures.CoupledCluster.CCBeH2MixedERI1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2AllERIs
open W4_CoupledCluster.CCBeH2Integrals Bank

-- The two hydrogen combinations in each pair use the same AO quartets.
def indices8 : List (Fin 138) :=
  [74, 87, 76, 89] ++
  [79, 90] ++
  [101, 111] ++
  [104, 112] ++
  [121, 129] ++
  [124, 136]

theorem mixed_8 : ∀ i ∈ indices8, twoCheck i = true := by
  unfold indices8
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply Mixed.check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2AllERIs
