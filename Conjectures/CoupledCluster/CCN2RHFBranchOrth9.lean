import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q9_0 : List (Fin 292) := [255, 256, 257, 258, 259, 260, 261, 262, 263]
private theorem q9_0_ok : ∀ s, q9_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q9_1 : List (Fin 292) := [264, 265, 266, 267]
private theorem q9_1_ok : ∀ s, q9_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets9 := q9_0 ++ q9_1
theorem quartets9_ok (s : SubInt) : quartets9.all (orthCheck s) = true := by
  simp only [quartets9, List.all_append, Bool.and_eq_true_iff]
  exact ⟨q9_0_ok s, q9_1_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
