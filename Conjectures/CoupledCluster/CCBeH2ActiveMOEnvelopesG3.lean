import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesData

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 60000
set_option Elab.async false

namespace W4_CoupledCluster.CCBeH2RHFBranch.MO

def indices3 : List (Fin 22) := [4, 10, 11, 12, 13, 15, 17, 19, 20, 21]

theorem verifiedG3 : ∀ i ∈ indices3, gCheck i = true := by decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.MO
