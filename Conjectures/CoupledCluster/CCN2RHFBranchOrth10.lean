import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q10_0 : List (Fin 292) := [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224]
private theorem q10_0_ok : ∀ s, q10_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q10_1 : List (Fin 292) := [268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291]
private theorem q10_1_ok : ∀ s, q10_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets10 := q10_0 ++ q10_1
theorem quartets10_ok (s : SubInt) : quartets10.all (orthCheck s) = true := by
  simp only [quartets10, List.all_append, Bool.and_eq_true_iff]
  exact ⟨q10_0_ok s, q10_1_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
