import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 611
theorem moment611_fast : wMomentFast 512 1344 3328 64 611 gramLines = moment611 := by decide +kernel
noncomputable def momentsBlock187 : List Int := [moment611]
theorem momentsBlock187_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (611+i) gramLines) = momentsBlock187 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock187, moment611_fast]
end Stage8Universal.D512
