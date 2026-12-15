import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesData

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 60000
set_option Elab.async false

namespace W4_CoupledCluster.CCBeH2RHFBranch.MO

def indices2 : List (Fin 22) := [2, 8, 14, 5, 6, 16]

theorem verifiedG2 : ∀ i ∈ indices2, gCheck i = true := by decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.MO
