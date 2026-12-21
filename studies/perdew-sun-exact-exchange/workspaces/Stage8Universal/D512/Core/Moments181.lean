import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 605
theorem moment605_fast : wMomentFast 512 1344 3328 64 605 gramLines = moment605 := by decide +kernel
noncomputable def momentsBlock181 : List Int := [moment605]
theorem momentsBlock181_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (605+i) gramLines) = momentsBlock181 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock181, moment605_fast]
end Stage8Universal.D512
