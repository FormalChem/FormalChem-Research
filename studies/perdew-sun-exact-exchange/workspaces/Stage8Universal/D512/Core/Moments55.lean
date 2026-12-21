import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 380
theorem moment380_fast : wMomentFast 512 1344 3328 64 380 gramLines = moment380 := by decide +kernel
momentDef 381
theorem moment381_fast : wMomentFast 512 1344 3328 64 381 gramLines = moment381 := by decide +kernel
momentDef 382
theorem moment382_fast : wMomentFast 512 1344 3328 64 382 gramLines = moment382 := by decide +kernel
momentDef 383
theorem moment383_fast : wMomentFast 512 1344 3328 64 383 gramLines = moment383 := by decide +kernel
noncomputable def momentsBlock55 : List Int := [moment380, moment381, moment382, moment383]
theorem momentsBlock55_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (380+i) gramLines) = momentsBlock55 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock55, moment380_fast, moment381_fast, moment382_fast, moment383_fast]
end Stage8Universal.D512
