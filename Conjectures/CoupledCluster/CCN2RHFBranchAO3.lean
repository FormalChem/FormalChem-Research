import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices3_0 : List (Fin 199) := [189, 162, 169, 170]
private theorem indices3_0_ok : batch indices3_0 = true := by decide +kernel
def indices3_1 : List (Fin 199) := [153, 155, 158, 164, 166]
private theorem indices3_1_ok : batch indices3_1 = true := by decide +kernel
def indices3_2 : List (Fin 199) := [38, 39, 40, 41, 51, 52]
private theorem indices3_2_ok : batch indices3_2 = true := by decide +kernel
def indices3_3 : List (Fin 199) := [94, 95, 96, 97, 106, 107]
private theorem indices3_3_ok : batch indices3_3 = true := by decide +kernel
def group3 := indices3_0 ++ indices3_1 ++ indices3_2 ++ indices3_3
theorem group3_ok (s : SubInt) {k : Fin 199} (h : k ∈ group3) :
    aoCheck s k = true := by
  refine batch_ok (ks := group3) ?_ s h
  simp only [group3, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨⟨indices3_0_ok, indices3_1_ok⟩, indices3_2_ok⟩, indices3_3_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
