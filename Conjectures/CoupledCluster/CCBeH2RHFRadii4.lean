import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows4 : List (Fin 138) :=
  [63, 66, 71, 73, 86] ++
  [96, 99, 110] ++
  [117, 127] ++
  [74, 87, 76, 89]

theorem checked4 : ∀ i ∈ rows4, verified i := by
  unfold rows4
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
