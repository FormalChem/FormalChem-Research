import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 625
theorem moment625_fast : wMomentFast 512 1344 3328 64 625 gramLines = moment625 := by decide +kernel
noncomputable def momentsBlock201 : List Int := [moment625]
theorem momentsBlock201_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (625+i) gramLines) = momentsBlock201 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock201, moment625_fast]
end Stage8Universal.D512
