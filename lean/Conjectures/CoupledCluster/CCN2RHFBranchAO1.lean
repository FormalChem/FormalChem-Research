import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices1_0 : List (Fin 199) := [66, 67, 68, 69]
private theorem indices1_0_ok : batch indices1_0 = true := by decide +kernel
def indices1_1 : List (Fin 199) := [109, 110, 113, 115]
private theorem indices1_1_ok : batch indices1_1 = true := by decide +kernel
def indices1_2 : List (Fin 199) := [190, 193, 194]
private theorem indices1_2_ok : batch indices1_2 = true := by decide +kernel
def indices1_3 : List (Fin 199) := [28, 29, 31, 34, 35, 45, 47]
private theorem indices1_3_ok : batch indices1_3 = true := by decide +kernel
def group1 := indices1_0 ++ indices1_1 ++ indices1_2 ++ indices1_3
theorem group1_ok (s : SubInt) {k : Fin 199} (h : k ∈ group1) :
    aoCheck s k = true := by
  refine batch_ok (ks := group1) ?_ s h
  simp only [group1, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨⟨indices1_0_ok, indices1_1_ok⟩, indices1_2_ok⟩, indices1_3_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
