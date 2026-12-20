import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 368
theorem moment368_fast : wMomentFast 512 1344 3328 64 368 gramLines = moment368 := by decide +kernel
momentDef 369
theorem moment369_fast : wMomentFast 512 1344 3328 64 369 gramLines = moment369 := by decide +kernel
momentDef 370
theorem moment370_fast : wMomentFast 512 1344 3328 64 370 gramLines = moment370 := by decide +kernel
momentDef 371
theorem moment371_fast : wMomentFast 512 1344 3328 64 371 gramLines = moment371 := by decide +kernel
noncomputable def momentsBlock52 : List Int := [moment368, moment369, moment370, moment371]
theorem momentsBlock52_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (368+i) gramLines) = momentsBlock52 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock52, moment368_fast, moment369_fast, moment370_fast, moment371_fast]
end Stage8Universal.D512
