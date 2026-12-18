import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q5_0 : List (Fin 292) := [165, 166, 167]
private theorem q5_0_ok : ∀ s, q5_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q5_1 : List (Fin 292) := [168, 169]
private theorem q5_1_ok : ∀ s, q5_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q5_2 : List (Fin 292) := [170]
private theorem q5_2_ok : ∀ s, q5_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets5 := q5_0 ++ q5_1 ++ q5_2
theorem quartets5_ok (s : SubInt) : quartets5.all (orthCheck s) = true := by
  simp only [quartets5, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q5_0_ok s, q5_1_ok s⟩, q5_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
