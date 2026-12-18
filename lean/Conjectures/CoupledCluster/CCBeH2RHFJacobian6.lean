import Conjectures.CoupledCluster.CCBeH2RHFJacobianModel

set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 60000

namespace W4_CoupledCluster.CCBeH2RHFBranch.Precise

theorem column6 : ∀ a, jacOK a 5 = true := by decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.Precise
