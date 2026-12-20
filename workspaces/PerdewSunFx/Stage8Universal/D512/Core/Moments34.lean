import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 296
theorem moment296_fast : wMomentFast 512 1344 3328 64 296 gramLines = moment296 := by decide +kernel
momentDef 297
theorem moment297_fast : wMomentFast 512 1344 3328 64 297 gramLines = moment297 := by decide +kernel
momentDef 298
theorem moment298_fast : wMomentFast 512 1344 3328 64 298 gramLines = moment298 := by decide +kernel
momentDef 299
theorem moment299_fast : wMomentFast 512 1344 3328 64 299 gramLines = moment299 := by decide +kernel
noncomputable def momentsBlock34 : List Int := [moment296, moment297, moment298, moment299]
theorem momentsBlock34_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (296+i) gramLines) = momentsBlock34 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock34, moment296_fast, moment297_fast, moment298_fast, moment299_fast]
end Stage8Universal.D512
