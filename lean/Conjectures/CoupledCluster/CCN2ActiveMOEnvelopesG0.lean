import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def keys0 : List (Fin 45) := [0, 1, 2, 3, 4]
theorem keys0_ok : ∀ s, keys0.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys5 : List (Fin 45) := [5, 6, 7, 8, 9]
theorem keys5_ok : ∀ s, keys5.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys10 : List (Fin 45) := [10, 11, 12, 13, 14]
theorem keys10_ok : ∀ s, keys10.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel

end
end W4_CoupledCluster.CCN2RHFBranch
