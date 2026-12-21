import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 624
theorem moment624_fast : wMomentFast 512 1344 3328 64 624 gramLines = moment624 := by decide +kernel
noncomputable def momentsBlock200 : List Int := [moment624]
theorem momentsBlock200_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (624+i) gramLines) = momentsBlock200 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock200, moment624_fast]
end Stage8Universal.D512
