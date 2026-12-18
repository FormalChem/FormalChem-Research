import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows8 : List (Fin 138) :=
  [34, 36, 39] ++
  [51, 53, 54]

theorem checked8 : ∀ i ∈ rows8, verified i := by
  unfold rows8
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
