import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices10_0 : List (Fin 199) := [179, 182, 186]
private theorem indices10_0_ok : batch indices10_0 = true := by decide +kernel
def indices10_1 : List (Fin 199) := [85, 91, 102, 116]
private theorem indices10_1_ok : batch indices10_1 = true := by decide +kernel
def indices10_2 : List (Fin 199) := [118]
private theorem indices10_2_ok : batch indices10_2 = true := by decide +kernel
def group10 := indices10_0 ++ indices10_1 ++ indices10_2
theorem group10_ok (s : SubInt) {k : Fin 199} (h : k ∈ group10) :
    aoCheck s k = true := by
  refine batch_ok (ks := group10) ?_ s h
  simp only [group10, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices10_0_ok, indices10_1_ok⟩, indices10_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
