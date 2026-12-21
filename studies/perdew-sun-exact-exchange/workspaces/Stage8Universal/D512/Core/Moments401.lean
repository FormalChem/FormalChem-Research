import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 945
theorem moment945_fast : wMomentFast 512 1344 3328 64 945 gramLines = moment945 := by decide +kernel
momentDef 946
theorem moment946_fast : wMomentFast 512 1344 3328 64 946 gramLines = moment946 := by decide +kernel
noncomputable def momentsBlock401 : List Int := [moment945, moment946]
theorem momentsBlock401_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (945+i) gramLines) = momentsBlock401 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock401, moment945_fast, moment946_fast]
end Stage8Universal.D512
