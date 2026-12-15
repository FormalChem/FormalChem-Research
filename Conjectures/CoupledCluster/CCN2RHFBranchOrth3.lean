import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q3_0 : List (Fin 292) := [116, 117, 118]
private theorem q3_0_ok : ∀ s, q3_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q3_1 : List (Fin 292) := [119, 120, 121, 122, 123, 124, 125, 126, 127]
private theorem q3_1_ok : ∀ s, q3_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q3_2 : List (Fin 292) := [128, 129, 130, 131, 132, 133, 134, 135]
private theorem q3_2_ok : ∀ s, q3_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets3 := q3_0 ++ q3_1 ++ q3_2
theorem quartets3_ok (s : SubInt) : quartets3.all (orthCheck s) = true := by
  simp only [quartets3, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q3_0_ok s, q3_1_ok s⟩, q3_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
