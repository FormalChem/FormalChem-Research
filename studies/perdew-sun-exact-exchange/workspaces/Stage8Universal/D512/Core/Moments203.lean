import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 627
theorem moment627_fast : wMomentFast 512 1344 3328 64 627 gramLines = moment627 := by decide +kernel
noncomputable def momentsBlock203 : List Int := [moment627]
theorem momentsBlock203_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (627+i) gramLines) = momentsBlock203 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock203, moment627_fast]
end Stage8Universal.D512
