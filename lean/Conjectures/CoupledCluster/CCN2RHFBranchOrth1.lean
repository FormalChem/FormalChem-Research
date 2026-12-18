import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q1_0 : List (Fin 292) := [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private theorem q1_0_ok : ∀ s, q1_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q1_1 : List (Fin 292) := [63, 64, 65, 66, 67, 68, 69, 70, 71]
private theorem q1_1_ok : ∀ s, q1_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q1_2 : List (Fin 292) := [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
private theorem q1_2_ok : ∀ s, q1_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets1 := q1_0 ++ q1_1 ++ q1_2
theorem quartets1_ok (s : SubInt) : quartets1.all (orthCheck s) = true := by
  simp only [quartets1, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q1_0_ok s, q1_1_ok s⟩, q1_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
