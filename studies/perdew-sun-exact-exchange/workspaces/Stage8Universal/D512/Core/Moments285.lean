import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 713
theorem moment713_fast : wMomentFast 512 1344 3328 64 713 gramLines = moment713 := by decide +kernel
momentDef 714
theorem moment714_fast : wMomentFast 512 1344 3328 64 714 gramLines = moment714 := by decide +kernel
noncomputable def momentsBlock285 : List Int := [moment713, moment714]
theorem momentsBlock285_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (713+i) gramLines) = momentsBlock285 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock285, moment713_fast, moment714_fast]
end Stage8Universal.D512
