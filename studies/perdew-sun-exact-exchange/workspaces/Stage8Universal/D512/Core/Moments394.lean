import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 931
theorem moment931_fast : wMomentFast 512 1344 3328 64 931 gramLines = moment931 := by decide +kernel
momentDef 932
theorem moment932_fast : wMomentFast 512 1344 3328 64 932 gramLines = moment932 := by decide +kernel
noncomputable def momentsBlock394 : List Int := [moment931, moment932]
theorem momentsBlock394_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (931+i) gramLines) = momentsBlock394 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock394, moment931_fast, moment932_fast]
end Stage8Universal.D512
