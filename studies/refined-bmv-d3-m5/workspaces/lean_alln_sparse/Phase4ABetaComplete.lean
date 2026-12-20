import Phase4ABetaStrip0
import Phase4ABetaStrip1
import Phase4ABetaStrip2
import Phase4ABetaStrip3
import Phase4ABetaStrip4
import Phase4ABetaStrip5
import Phase4ABetaStrip6
import Phase4ABetaStrip7
import Phase4ABetaStrip8
import Phase4ABetaStrip9
import Phase4ABetaStrip10
import Phase4ABetaStrip11
import Phase4ABetaStrip12
import Phase4ABetaStrip13
import Phase4ABetaStrip14
import Phase4ABetaStrip15
import Phase4ABetaStrip16
import Phase4ABetaStrip17
import Phase4ABetaStrip18
import Phase4ABetaStrip19
import Phase4ABetaStrip20
import Phase4ABetaStrip21
import Phase4ABetaStrip22
import Phase4ABetaStrip23
import Phase4ABetaStrip24
import Phase4ABetaStrip25
import Phase4ABetaStrip26
import Phase4ABetaStrip27
import Phase4ABetaStrip28
import Phase4ABetaStrip29
import Phase4ABetaStrip30
import Phase4ABetaStrip31
import Phase4ABetaStrip32
import Phase4ABetaStrip33
import Phase4ABetaStrip34
import Phase4ABetaStrip35
import Phase4ABetaStrip36
import Phase4ABetaStrip37
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Beta
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open Finset
private def allOrders := fixedOrders0 ++ (fixedOrders1 ++ (fixedOrders2 ++ (fixedOrders3 ++ (fixedOrders4 ++ (fixedOrders5 ++ (fixedOrders6 ++ (fixedOrders7 ++ (fixedOrders8 ++ (fixedOrders9 ++ (fixedOrders10 ++ (fixedOrders11 ++ (fixedOrders12 ++ (fixedOrders13 ++ (fixedOrders14 ++ (fixedOrders15 ++ (fixedOrders16 ++ (fixedOrders17 ++ (fixedOrders18 ++ (fixedOrders19 ++ (fixedOrders20 ++ (fixedOrders21 ++ (fixedOrders22 ++ (fixedOrders23 ++ (fixedOrders24 ++ (fixedOrders25 ++ (fixedOrders26 ++ (fixedOrders27 ++ (fixedOrders28 ++ (fixedOrders29 ++ (fixedOrders30 ++ (fixedOrders31 ++ (fixedOrders32 ++ (fixedOrders33 ++ (fixedOrders34 ++ (fixedOrders35 ++ (fixedOrders36 ++ (fixedOrders37)))))))))))))))))))))))))))))))))))))
private theorem allOrders_eq : allOrders = List.range' 18 374 := by decide +kernel
private theorem allOrders_checked : ∀ k∈allOrders, (fun K : Nat => ∀ e,InRange 22 e → ∀ L ≥ phase4aLcut K,0≤coeff univ phase4aTerm 20 4 K L e) k := List.forall_mem_append.mpr ⟨checkedOrders0,List.forall_mem_append.mpr ⟨checkedOrders1,List.forall_mem_append.mpr ⟨checkedOrders2,List.forall_mem_append.mpr ⟨checkedOrders3,List.forall_mem_append.mpr ⟨checkedOrders4,List.forall_mem_append.mpr ⟨checkedOrders5,List.forall_mem_append.mpr ⟨checkedOrders6,List.forall_mem_append.mpr ⟨checkedOrders7,List.forall_mem_append.mpr ⟨checkedOrders8,List.forall_mem_append.mpr ⟨checkedOrders9,List.forall_mem_append.mpr ⟨checkedOrders10,List.forall_mem_append.mpr ⟨checkedOrders11,List.forall_mem_append.mpr ⟨checkedOrders12,List.forall_mem_append.mpr ⟨checkedOrders13,List.forall_mem_append.mpr ⟨checkedOrders14,List.forall_mem_append.mpr ⟨checkedOrders15,List.forall_mem_append.mpr ⟨checkedOrders16,List.forall_mem_append.mpr ⟨checkedOrders17,List.forall_mem_append.mpr ⟨checkedOrders18,List.forall_mem_append.mpr ⟨checkedOrders19,List.forall_mem_append.mpr ⟨checkedOrders20,List.forall_mem_append.mpr ⟨checkedOrders21,List.forall_mem_append.mpr ⟨checkedOrders22,List.forall_mem_append.mpr ⟨checkedOrders23,List.forall_mem_append.mpr ⟨checkedOrders24,List.forall_mem_append.mpr ⟨checkedOrders25,List.forall_mem_append.mpr ⟨checkedOrders26,List.forall_mem_append.mpr ⟨checkedOrders27,List.forall_mem_append.mpr ⟨checkedOrders28,List.forall_mem_append.mpr ⟨checkedOrders29,List.forall_mem_append.mpr ⟨checkedOrders30,List.forall_mem_append.mpr ⟨checkedOrders31,List.forall_mem_append.mpr ⟨checkedOrders32,List.forall_mem_append.mpr ⟨checkedOrders33,List.forall_mem_append.mpr ⟨checkedOrders34,List.forall_mem_append.mpr ⟨checkedOrders35,List.forall_mem_append.mpr ⟨checkedOrders36,checkedOrders37⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem checked_beta (k : Nat) (lo : 18≤k) (hi : k<392) : (fun K : Nat => ∀ e,InRange 22 e → ∀ L ≥ phase4aLcut K,0≤coeff univ phase4aTerm 20 4 K L e) k := by
  apply allOrders_checked; rw [allOrders_eq,List.mem_range'_1]; omega
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Beta
