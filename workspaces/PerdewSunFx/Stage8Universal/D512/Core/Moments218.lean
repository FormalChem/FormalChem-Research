import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 642
theorem moment642_fast : wMomentFast 512 1344 3328 64 642 gramLines = moment642 := by decide +kernel
noncomputable def momentsBlock218 : List Int := [moment642]
theorem momentsBlock218_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (642+i) gramLines) = momentsBlock218 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock218, moment642_fast]
end Stage8Universal.D512
