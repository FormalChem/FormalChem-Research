import Conjectures.CoupledCluster.CCN2ContinuousBranchMoves

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCN2ActiveBridge (step)

def slice (i : Idx) (l : List (Idx × ℤ × Idx)) : List (Idx × ℤ × Row 15) :=
  l.foldr (fun p t => if (connect i p.2.2).isEmpty then t
    else (p.1,p.2.1,connect i p.2.2) :: t) []

def IsRow (i : Idx) : Prop := ∀ k, actions i k = slice i (moves k)

instance (i : Idx) : Decidable (IsRow i) := by unfold IsRow; infer_instance

private theorem row0 : ∀ i : Idx, 0 ≤ i.val → i.val < 5 → IsRow i := by decide +kernel
private theorem row5 : ∀ i : Idx, 5 ≤ i.val → i.val < 10 → IsRow i := by decide +kernel
private theorem row10 : ∀ i : Idx, 10 ≤ i.val → i.val < 15 → IsRow i := by decide +kernel
private theorem row15 : ∀ i : Idx, 15 ≤ i.val → i.val < 20 → IsRow i := by decide +kernel
private theorem row20 : ∀ i : Idx, 20 ≤ i.val → i.val < 25 → IsRow i := by decide +kernel
private theorem row25 : ∀ i : Idx, 25 ≤ i.val → i.val < 30 → IsRow i := by decide +kernel
private theorem row30 : ∀ i : Idx, 30 ≤ i.val → i.val < 35 → IsRow i := by decide +kernel
private theorem row35 : ∀ i : Idx, 35 ≤ i.val → i.val < 40 → IsRow i := by decide +kernel
private theorem row40 : ∀ i : Idx, 40 ≤ i.val → i.val < 45 → IsRow i := by decide +kernel
private theorem row45 : ∀ i : Idx, 45 ≤ i.val → i.val < 50 → IsRow i := by decide +kernel
private theorem row50 : ∀ i : Idx, 50 ≤ i.val → i.val < 55 → IsRow i := by decide +kernel

private theorem rows (i : Idx) : IsRow i := by
  by_cases h0 : i.val < 5
  · exact row0 i (by omega) h0
  by_cases h5 : i.val < 10
  · exact row5 i (by omega) h5
  by_cases h10 : i.val < 15
  · exact row10 i (by omega) h10
  by_cases h15 : i.val < 20
  · exact row15 i (by omega) h15
  by_cases h20 : i.val < 25
  · exact row20 i (by omega) h20
  by_cases h25 : i.val < 30
  · exact row25 i (by omega) h25
  by_cases h30 : i.val < 35
  · exact row30 i (by omega) h30
  by_cases h35 : i.val < 40
  · exact row35 i (by omega) h35
  by_cases h40 : i.val < 45
  · exact row40 i (by omega) h40
  by_cases h45 : i.val < 50
  · exact row45 i (by omega) h45
  exact row50 i (by omega) (by omega)

theorem actions_eq (i k : Idx) : actions i k = slice i (jumps fun j => step j k) := by
  rw [← moves_eq, rows i k]

end W4_CoupledCluster.CCN2ContinuousBranch
