import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 364
theorem moment364_fast : wMomentFast 512 1344 3328 64 364 gramLines = moment364 := by decide +kernel
momentDef 365
theorem moment365_fast : wMomentFast 512 1344 3328 64 365 gramLines = moment365 := by decide +kernel
momentDef 366
theorem moment366_fast : wMomentFast 512 1344 3328 64 366 gramLines = moment366 := by decide +kernel
momentDef 367
theorem moment367_fast : wMomentFast 512 1344 3328 64 367 gramLines = moment367 := by decide +kernel
noncomputable def momentsBlock51 : List Int := [moment364, moment365, moment366, moment367]
theorem momentsBlock51_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (364+i) gramLines) = momentsBlock51 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock51, moment364_fast, moment365_fast, moment366_fast, moment367_fast]
end Stage8Universal.D512
