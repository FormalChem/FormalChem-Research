import Conjectures.CoupledCluster.CCN2RHFBranchTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 50000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
noncomputable section

def q8_0 : List (Fin 292) := [225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243]
private theorem q8_0_ok : ∀ s, q8_0.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q8_1 : List (Fin 292) := [244, 245, 246, 247, 248, 249]
private theorem q8_1_ok : ∀ s, q8_1.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def q8_2 : List (Fin 292) := [250, 251, 252, 253, 254]
private theorem q8_2_ok : ∀ s, q8_2.all (orthCheck s) = true := by
  intro s
  fin_cases s <;> decide +kernel
def quartets8 := q8_0 ++ q8_1 ++ q8_2
theorem quartets8_ok (s : SubInt) : quartets8.all (orthCheck s) = true := by
  simp only [quartets8, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨q8_0_ok s, q8_1_ok s⟩, q8_2_ok s⟩

end
end W4_CoupledCluster.CCN2RHFBranch
