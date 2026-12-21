import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 216
theorem moment216_fast : wMomentFast 512 1344 3328 64 216 gramLines = moment216 := by decide +kernel
momentDef 217
theorem moment217_fast : wMomentFast 512 1344 3328 64 217 gramLines = moment217 := by decide +kernel
momentDef 218
theorem moment218_fast : wMomentFast 512 1344 3328 64 218 gramLines = moment218 := by decide +kernel
momentDef 219
theorem moment219_fast : wMomentFast 512 1344 3328 64 219 gramLines = moment219 := by decide +kernel
momentDef 220
theorem moment220_fast : wMomentFast 512 1344 3328 64 220 gramLines = moment220 := by decide +kernel
momentDef 221
theorem moment221_fast : wMomentFast 512 1344 3328 64 221 gramLines = moment221 := by decide +kernel
momentDef 222
theorem moment222_fast : wMomentFast 512 1344 3328 64 222 gramLines = moment222 := by decide +kernel
momentDef 223
theorem moment223_fast : wMomentFast 512 1344 3328 64 223 gramLines = moment223 := by decide +kernel
noncomputable def momentsBlock19 : List Int := [moment216, moment217, moment218, moment219, moment220, moment221, moment222, moment223]
theorem momentsBlock19_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (216+i) gramLines) = momentsBlock19 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock19, moment216_fast, moment217_fast, moment218_fast, moment219_fast, moment220_fast, moment221_fast, moment222_fast, moment223_fast]
end Stage8Universal.D512
