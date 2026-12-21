import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 851
theorem moment851_fast : wMomentFast 512 1344 3328 64 851 gramLines = moment851 := by decide +kernel
momentDef 852
theorem moment852_fast : wMomentFast 512 1344 3328 64 852 gramLines = moment852 := by decide +kernel
noncomputable def momentsBlock354 : List Int := [moment851, moment852]
theorem momentsBlock354_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (851+i) gramLines) = momentsBlock354 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock354, moment851_fast, moment852_fast]
end Stage8Universal.D512
