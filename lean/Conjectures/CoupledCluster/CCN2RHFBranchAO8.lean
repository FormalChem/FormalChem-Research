import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices8_0 : List (Fin 199) := [151, 152, 154, 156, 157, 159]
private theorem indices8_0_ok : batch indices8_0 = true := by decide +kernel
def indices8_1 : List (Fin 199) := [7, 8, 10, 13, 14]
private theorem indices8_1_ok : batch indices8_1 = true := by decide +kernel
def indices8_2 : List (Fin 199) := [64]
private theorem indices8_2_ok : batch indices8_2 = true := by decide +kernel
def group8 := indices8_0 ++ indices8_1 ++ indices8_2
theorem group8_ok (s : SubInt) {k : Fin 199} (h : k ∈ group8) :
    aoCheck s k = true := by
  refine batch_ok (ks := group8) ?_ s h
  simp only [group8, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices8_0_ok, indices8_1_ok⟩, indices8_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
