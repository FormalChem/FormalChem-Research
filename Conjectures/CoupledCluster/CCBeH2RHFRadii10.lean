import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows10 : List (Fin 138) :=
  [79, 90] ++
  [101, 111] ++
  [104, 112] ++
  [121, 129]

theorem checked10 : ∀ i ∈ rows10, verified i := by
  unfold rows10
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
