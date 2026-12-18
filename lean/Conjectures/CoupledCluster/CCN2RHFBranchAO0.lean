import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices0_0 : List (Fin 199) := [0, 1, 5, 9, 11, 22, 26, 30]
private theorem indices0_0_ok : batch indices0_0 = true := by decide +kernel
def indices0_1 : List (Fin 199) := [32, 42, 44, 53, 57, 123, 126, 128]
private theorem indices0_1_ok : batch indices0_1 = true := by decide +kernel
def group0 := indices0_0 ++ indices0_1
theorem group0_ok (s : SubInt) {k : Fin 199} (h : k ∈ group0) :
    aoCheck s k = true := by
  refine batch_ok (ks := group0) ?_ s h
  simp only [group0, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨indices0_0_ok, indices0_1_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
