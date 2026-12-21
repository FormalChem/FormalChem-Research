import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 292
theorem moment292_fast : wMomentFast 512 1344 3328 64 292 gramLines = moment292 := by decide +kernel
momentDef 293
theorem moment293_fast : wMomentFast 512 1344 3328 64 293 gramLines = moment293 := by decide +kernel
momentDef 294
theorem moment294_fast : wMomentFast 512 1344 3328 64 294 gramLines = moment294 := by decide +kernel
momentDef 295
theorem moment295_fast : wMomentFast 512 1344 3328 64 295 gramLines = moment295 := by decide +kernel
noncomputable def momentsBlock33 : List Int := [moment292, moment293, moment294, moment295]
theorem momentsBlock33_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (292+i) gramLines) = momentsBlock33 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock33, moment292_fast, moment293_fast, moment294_fast, moment295_fast]
end Stage8Universal.D512
