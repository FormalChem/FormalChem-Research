import Conjectures.CoupledCluster.CCBeH2RHFPatch

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 60000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

theorem patchPair3 : patchOK 4 ∧ patchOK 5 := by
  unfold patchOK
  decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
