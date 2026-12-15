import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices13_0 : List (Fin 199) := [196]
private theorem indices13_0_ok : batch indices13_0 = true := by decide +kernel
def indices13_1 : List (Fin 199) := [197]
private theorem indices13_1_ok : batch indices13_1 = true := by decide +kernel
def indices13_2 : List (Fin 199) := [81, 82, 98, 108]
private theorem indices13_2_ok : batch indices13_2 = true := by decide +kernel
def group13 := indices13_0 ++ indices13_1 ++ indices13_2
theorem group13_ok (s : SubInt) {k : Fin 199} (h : k ∈ group13) :
    aoCheck s k = true := by
  refine batch_ok (ks := group13) ?_ s h
  simp only [group13, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices13_0_ok, indices13_1_ok⟩, indices13_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
