import Conjectures.CoupledCluster.CCN2RHFBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def indices6_0 : List (Fin 199) := [48, 49, 59, 60, 61, 63]
private theorem indices6_0_ok : batch indices6_0 = true := by decide +kernel
def indices6_1 : List (Fin 199) := [176, 181, 184, 185]
private theorem indices6_1_ok : batch indices6_1 = true := by decide +kernel
def indices6_2 : List (Fin 199) := [70, 71, 72, 73, 74, 77, 79]
private theorem indices6_2_ok : batch indices6_2 = true := by decide +kernel
def group6 := indices6_0 ++ indices6_1 ++ indices6_2
theorem group6_ok (s : SubInt) {k : Fin 199} (h : k ∈ group6) :
    aoCheck s k = true := by
  refine batch_ok (ks := group6) ?_ s h
  simp only [group6, batch, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨indices6_0_ok, indices6_1_ok⟩, indices6_2_ok⟩

end
end W4_CoupledCluster.CCN2RHFBranch
