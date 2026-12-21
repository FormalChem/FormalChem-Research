import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 344
theorem moment344_fast : wMomentFast 512 1344 3328 64 344 gramLines = moment344 := by decide +kernel
momentDef 345
theorem moment345_fast : wMomentFast 512 1344 3328 64 345 gramLines = moment345 := by decide +kernel
momentDef 346
theorem moment346_fast : wMomentFast 512 1344 3328 64 346 gramLines = moment346 := by decide +kernel
momentDef 347
theorem moment347_fast : wMomentFast 512 1344 3328 64 347 gramLines = moment347 := by decide +kernel
noncomputable def momentsBlock46 : List Int := [moment344, moment345, moment346, moment347]
theorem momentsBlock46_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (344+i) gramLines) = momentsBlock46 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock46, moment344_fast, moment345_fast, moment346_fast, moment347_fast]
end Stage8Universal.D512
