import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 468
theorem moment468_fast : wMomentFast 512 1344 3328 64 468 gramLines = moment468 := by decide +kernel
momentDef 469
theorem moment469_fast : wMomentFast 512 1344 3328 64 469 gramLines = moment469 := by decide +kernel
noncomputable def momentsBlock98 : List Int := [moment468, moment469]
theorem momentsBlock98_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (468+i) gramLines) = momentsBlock98 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock98, moment468_fast, moment469_fast]
end Stage8Universal.D512
