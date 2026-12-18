import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q7_0 : List (Fin 292) := [185, 186, 187, 188]
private theorem q7_0_ok : ∀ s, q7_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q7_1 : List (Fin 292) := [189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]
private theorem q7_1_ok : ∀ s, q7_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets7 := q7_0 ++ q7_1
theorem quartets7_ok (s : SubInt) : quartets7.all (orthCheck s) = true := by
  simp only [quartets7, List.all_append, Bool.and_eq_true_iff]
  exact ⟨q7_0_ok s, q7_1_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
