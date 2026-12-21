import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 658
theorem moment658_fast : wMomentFast 512 1344 3328 64 658 gramLines = moment658 := by decide +kernel
noncomputable def momentsBlock234 : List Int := [moment658]
theorem momentsBlock234_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (658+i) gramLines) = momentsBlock234 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock234, moment658_fast]
end Stage8Universal.D512
