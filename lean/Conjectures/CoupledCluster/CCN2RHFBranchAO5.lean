import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices5_0 : List (Fin 199) := [104, 105, 111, 112, 114, 117]
private theorem indices5_0_ok : batch indices5_0 = true := by decide +kernel
def indices5_1 : List (Fin 199) := [160, 161, 163, 165, 167]
private theorem indices5_1_ok : batch indices5_1 = true := by decide +kernel
def indices5_2 : List (Fin 199) := [148, 149, 150, 177, 178]
private theorem indices5_2_ok : batch indices5_2 = true := by decide +kernel
def group5 := indices5_0 ++ indices5_1 ++ indices5_2
theorem group5_ok (s : SubInt) {k : Fin 199} (h : k ∈ group5) :
    aoCheck s k = true := by
  refine batch_ok (ks := group5) ?_ s h
  simp only [group5, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices5_0_ok, indices5_1_ok⟩, indices5_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
