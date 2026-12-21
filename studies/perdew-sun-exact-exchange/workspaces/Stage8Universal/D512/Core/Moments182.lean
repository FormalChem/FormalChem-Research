import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 606
theorem moment606_fast : wMomentFast 512 1344 3328 64 606 gramLines = moment606 := by decide +kernel
noncomputable def momentsBlock182 : List Int := [moment606]
theorem momentsBlock182_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (606+i) gramLines) = momentsBlock182 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock182, moment606_fast]
end Stage8Universal.D512
