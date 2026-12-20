import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 498
theorem moment498_fast : wMomentFast 512 1344 3328 64 498 gramLines = moment498 := by decide +kernel
momentDef 499
theorem moment499_fast : wMomentFast 512 1344 3328 64 499 gramLines = moment499 := by decide +kernel
noncomputable def momentsBlock113 : List Int := [moment498, moment499]
theorem momentsBlock113_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (498+i) gramLines) = momentsBlock113 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock113, moment498_fast, moment499_fast]
end Stage8Universal.D512
