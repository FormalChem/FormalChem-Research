import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 488
theorem moment488_fast : wMomentFast 512 1344 3328 64 488 gramLines = moment488 := by decide +kernel
momentDef 489
theorem moment489_fast : wMomentFast 512 1344 3328 64 489 gramLines = moment489 := by decide +kernel
noncomputable def momentsBlock108 : List Int := [moment488, moment489]
theorem momentsBlock108_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (488+i) gramLines) = momentsBlock108 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock108, moment488_fast, moment489_fast]
end Stage8Universal.D512
