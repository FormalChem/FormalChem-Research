import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices4_0 : List (Fin 199) := [168, 187, 188, 191, 192]
private theorem indices4_0_ok : batch indices4_0 = true := by decide +kernel
def indices4_1 : List (Fin 199) := [138, 139, 143, 144, 145, 146]
private theorem indices4_1_ok : batch indices4_1 = true := by decide +kernel
def indices4_2 : List (Fin 199) := [83, 84, 88, 90, 99, 101]
private theorem indices4_2_ok : batch indices4_2 = true := by decide +kernel
def group4 := indices4_0 ++ indices4_1 ++ indices4_2
theorem group4_ok (s : SubInt) {k : Fin 199} (h : k ∈ group4) :
    aoCheck s k = true := by
  refine batch_ok (ks := group4) ?_ s h
  simp only [group4, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices4_0_ok, indices4_1_ok⟩, indices4_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
