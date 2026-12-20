import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 482
theorem moment482_fast : wMomentFast 512 1344 3328 64 482 gramLines = moment482 := by decide +kernel
momentDef 483
theorem moment483_fast : wMomentFast 512 1344 3328 64 483 gramLines = moment483 := by decide +kernel
noncomputable def momentsBlock105 : List Int := [moment482, moment483]
theorem momentsBlock105_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (482+i) gramLines) = momentsBlock105 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock105, moment482_fast, moment483_fast]
end Stage8Universal.D512
