import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesData

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 60000
set_option Elab.async false

namespace W4_CoupledCluster.CCBeH2RHFBranch.MO

def indices1 : List (Fin 22) := [0, 1, 3, 7, 9, 18]

theorem verifiedG1 : ∀ i ∈ indices1, gCheck i = true := by decide +kernel

end W4_CoupledCluster.CCBeH2RHFBranch.MO
