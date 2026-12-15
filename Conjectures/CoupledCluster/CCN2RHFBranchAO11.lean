import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices11_0 : List (Fin 199) := [15, 16, 17, 18, 19, 20, 21]
private theorem indices11_0_ok : batch indices11_0 = true := by decide +kernel
def indices11_1 : List (Fin 199) := [124, 125, 127, 129, 130, 136, 137]
private theorem indices11_1_ok : batch indices11_1 = true := by decide +kernel
def indices11_2 : List (Fin 199) := [27, 33, 46, 58, 62]
private theorem indices11_2_ok : batch indices11_2 = true := by decide +kernel
def group11 := indices11_0 ++ indices11_1 ++ indices11_2
theorem group11_ok (s : SubInt) {k : Fin 199} (h : k ∈ group11) :
    aoCheck s k = true := by
  refine batch_ok (ks := group11) ?_ s h
  simp only [group11, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices11_0_ok, indices11_1_ok⟩, indices11_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
