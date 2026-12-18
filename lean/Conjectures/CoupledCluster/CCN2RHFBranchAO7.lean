import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices7_0 : List (Fin 199) := [135, 142, 171, 173, 175, 180, 183, 195]
private theorem indices7_0_ok : batch indices7_0 = true := by decide +kernel
def group7 := indices7_0
theorem group7_ok (s : SubInt) {k : Fin 199} (h : k ∈ group7) :
    aoCheck s k = true := by
  refine batch_ok (ks := group7) ?_ s h
  exact indices7_0_ok

end
end W4_CoupledCluster.CCN2RHFBranch
