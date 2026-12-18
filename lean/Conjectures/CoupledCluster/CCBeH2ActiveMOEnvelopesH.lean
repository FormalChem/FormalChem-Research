import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesData

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 60000
set_option Elab.async false

namespace W4_CoupledCluster.CCBeH2RHFBranch.MO

theorem verifiedH : HChecks := by
  unfold HChecks
  decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.MO
