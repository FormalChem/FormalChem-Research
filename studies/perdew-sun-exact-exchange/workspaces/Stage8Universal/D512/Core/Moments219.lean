import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 643
theorem moment643_fast : wMomentFast 512 1344 3328 64 643 gramLines = moment643 := by decide +kernel
noncomputable def momentsBlock219 : List Int := [moment643]
theorem momentsBlock219_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (643+i) gramLines) = momentsBlock219 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock219, moment643_fast]
end Stage8Universal.D512
