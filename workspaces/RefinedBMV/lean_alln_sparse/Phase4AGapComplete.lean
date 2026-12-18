import Phase4AGapStrip0
import Phase4AGapStrip1
import Phase4AGapStrip2
import Phase4AGapStrip3
import Phase4AGapStrip4
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Gap
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open Finset
private def allOrders := fixedOrders0 ++ (fixedOrders1 ++ (fixedOrders2 ++ (fixedOrders3 ++ (fixedOrders4))))
private theorem allOrders_eq : allOrders = List.range' 5 48 := by decide +kernel
private theorem allOrders_checked : ∀ k∈allOrders, (fun L : Nat => ∀ e,InRange 22 e → ∀ K ≥ phase4aKcut L,0≤coeff univ phase4aTerm 20 4 K L e) k := List.forall_mem_append.mpr ⟨checkedOrders0,List.forall_mem_append.mpr ⟨checkedOrders1,List.forall_mem_append.mpr ⟨checkedOrders2,List.forall_mem_append.mpr ⟨checkedOrders3,checkedOrders4⟩⟩⟩⟩
theorem checked_gap (k : Nat) (lo : 5≤k) (hi : k<53) : (fun L : Nat => ∀ e,InRange 22 e → ∀ K ≥ phase4aKcut L,0≤coeff univ phase4aTerm 20 4 K L e) k := by
  apply allOrders_checked; rw [allOrders_eq,List.mem_range'_1]; omega
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Gap
