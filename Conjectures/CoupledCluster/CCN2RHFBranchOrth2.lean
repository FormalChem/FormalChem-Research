import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q2_0 : List (Fin 292) := [100, 101, 102, 103, 104, 105]
private theorem q2_0_ok : ∀ s, q2_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q2_1 : List (Fin 292) := [106, 107, 108, 109, 110, 111]
private theorem q2_1_ok : ∀ s, q2_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q2_2 : List (Fin 292) := [112, 113, 114, 115]
private theorem q2_2_ok : ∀ s, q2_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets2 := q2_0 ++ q2_1 ++ q2_2
theorem quartets2_ok (s : SubInt) : quartets2.all (orthCheck s) = true := by
  simp only [quartets2, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q2_0_ok s, q2_1_ok s⟩, q2_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
