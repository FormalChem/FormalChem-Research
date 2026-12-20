import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 232
theorem moment232_fast : wMomentFast 512 1344 3328 64 232 gramLines = moment232 := by decide +kernel
momentDef 233
theorem moment233_fast : wMomentFast 512 1344 3328 64 233 gramLines = moment233 := by decide +kernel
momentDef 234
theorem moment234_fast : wMomentFast 512 1344 3328 64 234 gramLines = moment234 := by decide +kernel
momentDef 235
theorem moment235_fast : wMomentFast 512 1344 3328 64 235 gramLines = moment235 := by decide +kernel
momentDef 236
theorem moment236_fast : wMomentFast 512 1344 3328 64 236 gramLines = moment236 := by decide +kernel
momentDef 237
theorem moment237_fast : wMomentFast 512 1344 3328 64 237 gramLines = moment237 := by decide +kernel
momentDef 238
theorem moment238_fast : wMomentFast 512 1344 3328 64 238 gramLines = moment238 := by decide +kernel
momentDef 239
theorem moment239_fast : wMomentFast 512 1344 3328 64 239 gramLines = moment239 := by decide +kernel
noncomputable def momentsBlock21 : List Int := [moment232, moment233, moment234, moment235, moment236, moment237, moment238, moment239]
theorem momentsBlock21_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (232+i) gramLines) = momentsBlock21 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock21, moment232_fast, moment233_fast, moment234_fast, moment235_fast, moment236_fast, moment237_fast, moment238_fast, moment239_fast]
end Stage8Universal.D512
