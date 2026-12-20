import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 432
theorem moment432_fast : wMomentFast 512 1344 3328 64 432 gramLines = moment432 := by decide +kernel
momentDef 433
theorem moment433_fast : wMomentFast 512 1344 3328 64 433 gramLines = moment433 := by decide +kernel
noncomputable def momentsBlock80 : List Int := [moment432, moment433]
theorem momentsBlock80_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (432+i) gramLines) = momentsBlock80 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock80, moment432_fast, moment433_fast]
end Stage8Universal.D512
