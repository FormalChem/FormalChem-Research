import Conjectures.CoupledCluster.CCN2RHFBranchLevels

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

namespace W4_CoupledCluster.CCN2RHFBranch

theorem gapCheck1 : ∀ b, gapCheck 1 b = true := by
  intro b
  fin_cases b <;> decide +kernel

end W4_CoupledCluster.CCN2RHFBranch
