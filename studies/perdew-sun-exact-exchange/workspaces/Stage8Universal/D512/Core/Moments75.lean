import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 422
theorem moment422_fast : wMomentFast 512 1344 3328 64 422 gramLines = moment422 := by decide +kernel
momentDef 423
theorem moment423_fast : wMomentFast 512 1344 3328 64 423 gramLines = moment423 := by decide +kernel
noncomputable def momentsBlock75 : List Int := [moment422, moment423]
theorem momentsBlock75_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (422+i) gramLines) = momentsBlock75 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock75, moment422_fast, moment423_fast]
end Stage8Universal.D512
