import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def keys15 : List (Fin 45) := [15, 16, 17, 18, 19]
theorem keys15_ok : ∀ s, keys15.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys20 : List (Fin 45) := [20, 21, 22, 23, 24]
theorem keys20_ok : ∀ s, keys20.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys25 : List (Fin 45) := [25, 26, 27, 28, 29]
theorem keys25_ok : ∀ s, keys25.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel

end
end W4_CoupledCluster.CCN2RHFBranch
