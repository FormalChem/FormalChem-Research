import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q4_0 : List (Fin 292) := [136, 137, 138, 139, 140]
private theorem q4_0_ok : ∀ s, q4_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q4_1 : List (Fin 292) := [141, 142, 143, 144, 145]
private theorem q4_1_ok : ∀ s, q4_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q4_2 : List (Fin 292) := [146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164]
private theorem q4_2_ok : ∀ s, q4_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets4 := q4_0 ++ q4_1 ++ q4_2
theorem quartets4_ok (s : SubInt) : quartets4.all (orthCheck s) = true := by
  simp only [quartets4, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q4_0_ok s, q4_1_ok s⟩, q4_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
