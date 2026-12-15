import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q6_0 : List (Fin 292) := [171, 172, 173, 174]
private theorem q6_0_ok : ∀ s, q6_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q6_1 : List (Fin 292) := [175, 176, 177, 178, 179, 180, 181]
private theorem q6_1_ok : ∀ s, q6_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q6_2 : List (Fin 292) := [182, 183, 184]
private theorem q6_2_ok : ∀ s, q6_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets6 := q6_0 ++ q6_1 ++ q6_2
theorem quartets6_ok (s : SubInt) : quartets6.all (orthCheck s) = true := by
  simp only [quartets6, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q6_0_ok s, q6_1_ok s⟩, q6_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
