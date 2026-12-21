import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 240
theorem moment240_fast : wMomentFast 512 1344 3328 64 240 gramLines = moment240 := by decide +kernel
momentDef 241
theorem moment241_fast : wMomentFast 512 1344 3328 64 241 gramLines = moment241 := by decide +kernel
momentDef 242
theorem moment242_fast : wMomentFast 512 1344 3328 64 242 gramLines = moment242 := by decide +kernel
momentDef 243
theorem moment243_fast : wMomentFast 512 1344 3328 64 243 gramLines = moment243 := by decide +kernel
momentDef 244
theorem moment244_fast : wMomentFast 512 1344 3328 64 244 gramLines = moment244 := by decide +kernel
momentDef 245
theorem moment245_fast : wMomentFast 512 1344 3328 64 245 gramLines = moment245 := by decide +kernel
momentDef 246
theorem moment246_fast : wMomentFast 512 1344 3328 64 246 gramLines = moment246 := by decide +kernel
momentDef 247
theorem moment247_fast : wMomentFast 512 1344 3328 64 247 gramLines = moment247 := by decide +kernel
noncomputable def momentsBlock22 : List Int := [moment240, moment241, moment242, moment243, moment244, moment245, moment246, moment247]
theorem momentsBlock22_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (240+i) gramLines) = momentsBlock22 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock22, moment240_fast, moment241_fast, moment242_fast, moment243_fast, moment244_fast, moment245_fast, moment246_fast, moment247_fast]
end Stage8Universal.D512
