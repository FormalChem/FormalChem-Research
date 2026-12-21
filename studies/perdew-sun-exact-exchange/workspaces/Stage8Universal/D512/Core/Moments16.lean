import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 192
theorem moment192_fast : wMomentFast 512 1344 3328 64 192 gramLines = moment192 := by decide +kernel
momentDef 193
theorem moment193_fast : wMomentFast 512 1344 3328 64 193 gramLines = moment193 := by decide +kernel
momentDef 194
theorem moment194_fast : wMomentFast 512 1344 3328 64 194 gramLines = moment194 := by decide +kernel
momentDef 195
theorem moment195_fast : wMomentFast 512 1344 3328 64 195 gramLines = moment195 := by decide +kernel
momentDef 196
theorem moment196_fast : wMomentFast 512 1344 3328 64 196 gramLines = moment196 := by decide +kernel
momentDef 197
theorem moment197_fast : wMomentFast 512 1344 3328 64 197 gramLines = moment197 := by decide +kernel
momentDef 198
theorem moment198_fast : wMomentFast 512 1344 3328 64 198 gramLines = moment198 := by decide +kernel
momentDef 199
theorem moment199_fast : wMomentFast 512 1344 3328 64 199 gramLines = moment199 := by decide +kernel
noncomputable def momentsBlock16 : List Int := [moment192, moment193, moment194, moment195, moment196, moment197, moment198, moment199]
theorem momentsBlock16_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (192+i) gramLines) = momentsBlock16 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock16, moment192_fast, moment193_fast, moment194_fast, moment195_fast, moment196_fast, moment197_fast, moment198_fast, moment199_fast]
end Stage8Universal.D512
