import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 502
theorem moment502_fast : wMomentFast 512 1344 3328 64 502 gramLines = moment502 := by decide +kernel
momentDef 503
theorem moment503_fast : wMomentFast 512 1344 3328 64 503 gramLines = moment503 := by decide +kernel
noncomputable def momentsBlock115 : List Int := [moment502, moment503]
theorem momentsBlock115_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (502+i) gramLines) = momentsBlock115 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock115, moment502_fast, moment503_fast]
end Stage8Universal.D512
