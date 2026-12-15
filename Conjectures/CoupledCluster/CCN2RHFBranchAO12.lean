import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices12_0 : List (Fin 199) := [86, 87, 89, 92, 93, 100, 103]
private theorem indices12_0_ok : batch indices12_0 = true := by decide +kernel
def indices12_1 : List (Fin 199) := [2, 3, 4, 6, 12]
private theorem indices12_1_ok : batch indices12_1 = true := by decide +kernel
def indices12_2 : List (Fin 199) := [36, 37, 50, 65]
private theorem indices12_2_ok : batch indices12_2 = true := by decide +kernel
def group12 := indices12_0 ++ indices12_1 ++ indices12_2
theorem group12_ok (s : SubInt) {k : Fin 199} (h : k ∈ group12) :
    aoCheck s k = true := by
  refine batch_ok (ks := group12) ?_ s h
  simp only [group12, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices12_0_ok, indices12_1_ok⟩, indices12_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
