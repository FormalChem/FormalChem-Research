import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q0_0 : List (Fin 292) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
private theorem q0_0_ok : ∀ s, q0_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q0_1 : List (Fin 292) := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
private theorem q0_1_ok : ∀ s, q0_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q0_2 : List (Fin 292) := [34, 35, 36, 37, 38, 39, 40, 41, 42]
private theorem q0_2_ok : ∀ s, q0_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets0 := q0_0 ++ q0_1 ++ q0_2
theorem quartets0_ok (s : SubInt) : quartets0.all (orthCheck s) = true := by
  simp only [quartets0, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q0_0_ok s, q0_1_ok s⟩, q0_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
