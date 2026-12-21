import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 360
theorem moment360_fast : wMomentFast 512 1344 3328 64 360 gramLines = moment360 := by decide +kernel
momentDef 361
theorem moment361_fast : wMomentFast 512 1344 3328 64 361 gramLines = moment361 := by decide +kernel
momentDef 362
theorem moment362_fast : wMomentFast 512 1344 3328 64 362 gramLines = moment362 := by decide +kernel
momentDef 363
theorem moment363_fast : wMomentFast 512 1344 3328 64 363 gramLines = moment363 := by decide +kernel
noncomputable def momentsBlock50 : List Int := [moment360, moment361, moment362, moment363]
theorem momentsBlock50_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (360+i) gramLines) = momentsBlock50 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock50, moment360_fast, moment361_fast, moment362_fast, moment363_fast]
end Stage8Universal.D512
