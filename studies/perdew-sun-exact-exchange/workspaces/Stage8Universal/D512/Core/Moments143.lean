import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 558
theorem moment558_fast : wMomentFast 512 1344 3328 64 558 gramLines = moment558 := by decide +kernel
momentDef 559
theorem moment559_fast : wMomentFast 512 1344 3328 64 559 gramLines = moment559 := by decide +kernel
noncomputable def momentsBlock143 : List Int := [moment558, moment559]
theorem momentsBlock143_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (558+i) gramLines) = momentsBlock143 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock143, moment558_fast, moment559_fast]
end Stage8Universal.D512
