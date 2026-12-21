import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 340
theorem moment340_fast : wMomentFast 512 1344 3328 64 340 gramLines = moment340 := by decide +kernel
momentDef 341
theorem moment341_fast : wMomentFast 512 1344 3328 64 341 gramLines = moment341 := by decide +kernel
momentDef 342
theorem moment342_fast : wMomentFast 512 1344 3328 64 342 gramLines = moment342 := by decide +kernel
momentDef 343
theorem moment343_fast : wMomentFast 512 1344 3328 64 343 gramLines = moment343 := by decide +kernel
noncomputable def momentsBlock45 : List Int := [moment340, moment341, moment342, moment343]
theorem momentsBlock45_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (340+i) gramLines) = momentsBlock45 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock45, moment340_fast, moment341_fast, moment342_fast, moment343_fast]
end Stage8Universal.D512
