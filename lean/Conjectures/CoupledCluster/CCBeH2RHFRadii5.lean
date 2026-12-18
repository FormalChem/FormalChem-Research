import Conjectures.CoupledCluster.CCBeH2RHFTaylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

def rows5 : List (Fin 138) :=
  [0, 1, 3, 5] ++
  [8, 12, 14, 16] ++
  [19, 23, 25, 42] ++
  [44, 59, 61, 64] ++
  [68, 82, 94, 97] ++
  [107, 116, 119, 123] ++
  [125, 134]

theorem checked5 : ∀ i ∈ rows5, verified i := by
  unfold rows5
  simp only [List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    apply check_batch
    decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
