import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices2_0 : List (Fin 199) := [198]
private theorem indices2_0_ok : batch indices2_0 = true := by decide +kernel
def indices2_1 : List (Fin 199) := [119, 120, 121, 122]
private theorem indices2_1_ok : batch indices2_1 = true := by decide +kernel
def indices2_2 : List (Fin 199) := [23, 54, 24, 25, 43, 55, 56]
private theorem indices2_2_ok : batch indices2_2 = true := by decide +kernel
def group2 := indices2_0 ++ indices2_1 ++ indices2_2
theorem group2_ok (s : SubInt) {k : Fin 199} (h : k ∈ group2) :
    aoCheck s k = true := by
  refine batch_ok (ks := group2) ?_ s h
  simp only [group2, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices2_0_ok, indices2_1_ok⟩, indices2_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
