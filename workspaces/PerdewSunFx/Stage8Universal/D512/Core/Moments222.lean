import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 646
theorem moment646_fast : wMomentFast 512 1344 3328 64 646 gramLines = moment646 := by decide +kernel
noncomputable def momentsBlock222 : List Int := [moment646]
theorem momentsBlock222_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (646+i) gramLines) = momentsBlock222 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock222, moment646_fast]
end Stage8Universal.D512
