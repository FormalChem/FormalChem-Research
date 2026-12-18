import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows6 : List (Fin 138) :=
  [37, 40, 55] ++
  [77, 80, 91] ++
  [102, 105, 113] ++
  [118, 122, 130]

theorem checked6 : ∀ i ∈ rows6, verified i := by
  unfold rows6
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
