import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices9_0 : List (Fin 199) := [147, 172, 174]
private theorem indices9_0_ok : batch indices9_0 = true := by decide +kernel
def indices9_1 : List (Fin 199) := [131, 132, 133, 134, 140, 141]
private theorem indices9_1_ok : batch indices9_1 = true := by decide +kernel
def indices9_2 : List (Fin 199) := [75, 76, 78, 80]
private theorem indices9_2_ok : batch indices9_2 = true := by decide +kernel
def group9 := indices9_0 ++ indices9_1 ++ indices9_2
theorem group9_ok (s : SubInt) {k : Fin 199} (h : k ∈ group9) :
    aoCheck s k = true := by
  refine batch_ok (ks := group9) ?_ s h
  simp only [group9, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices9_0_ok, indices9_1_ok⟩, indices9_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
