import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

theorem hChecked0 : ∀ p, checkH 0 p = true := by
  intro p
  fin_cases p <;> decide +kernel

end
end W4_CoupledCluster.CCN2RHFBranch
