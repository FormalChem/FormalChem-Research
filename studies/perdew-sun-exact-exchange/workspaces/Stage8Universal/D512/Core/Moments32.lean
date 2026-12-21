import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 288
theorem moment288_fast : wMomentFast 512 1344 3328 64 288 gramLines = moment288 := by decide +kernel
momentDef 289
theorem moment289_fast : wMomentFast 512 1344 3328 64 289 gramLines = moment289 := by decide +kernel
momentDef 290
theorem moment290_fast : wMomentFast 512 1344 3328 64 290 gramLines = moment290 := by decide +kernel
momentDef 291
theorem moment291_fast : wMomentFast 512 1344 3328 64 291 gramLines = moment291 := by decide +kernel
noncomputable def momentsBlock32 : List Int := [moment288, moment289, moment290, moment291]
theorem momentsBlock32_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (288+i) gramLines) = momentsBlock32 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock32, moment288_fast, moment289_fast, moment290_fast, moment291_fast]
end Stage8Universal.D512
