import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 264
theorem moment264_fast : wMomentFast 512 1344 3328 64 264 gramLines = moment264 := by decide +kernel
momentDef 265
theorem moment265_fast : wMomentFast 512 1344 3328 64 265 gramLines = moment265 := by decide +kernel
momentDef 266
theorem moment266_fast : wMomentFast 512 1344 3328 64 266 gramLines = moment266 := by decide +kernel
momentDef 267
theorem moment267_fast : wMomentFast 512 1344 3328 64 267 gramLines = moment267 := by decide +kernel
noncomputable def momentsBlock26 : List Int := [moment264, moment265, moment266, moment267]
theorem momentsBlock26_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (264+i) gramLines) = momentsBlock26 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock26, moment264_fast, moment265_fast, moment266_fast, moment267_fast]
end Stage8Universal.D512
