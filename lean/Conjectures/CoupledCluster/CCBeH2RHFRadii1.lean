import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows1 : List (Fin 138) :=
  [2, 4, 6, 9] ++
  [7, 10, 31, 49] ++
  [13, 24, 43] ++
  [15, 17, 20, 26]

theorem checked1 : ∀ i ∈ rows1, verified i := by
  unfold rows1
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
