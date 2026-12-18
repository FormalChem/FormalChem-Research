import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def keys30 : List (Fin 45) := [30, 31, 32, 33, 34]
theorem keys30_ok : ∀ s, keys30.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys35 : List (Fin 45) := [35, 36, 37, 38, 39]
theorem keys35_ok : ∀ s, keys35.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def keys40 : List (Fin 45) := [40, 41, 42, 43, 44]
theorem keys40_ok : ∀ s, keys40.all (checkG s) = true := by
  intro s
  fin_cases s <;> decide +kernel

end
end W4_CoupledCluster.CCN2RHFBranch
