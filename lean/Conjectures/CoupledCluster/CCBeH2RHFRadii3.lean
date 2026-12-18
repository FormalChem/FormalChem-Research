import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows3 : List (Fin 138) :=
  [60, 62, 65, 69] ++
  [70, 72, 75, 78] ++
  [83, 84, 85] ++
  [88]

theorem checked3 : ∀ i ∈ rows3, verified i := by
  unfold rows3
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
