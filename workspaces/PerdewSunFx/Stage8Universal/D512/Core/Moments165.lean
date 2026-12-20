import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 589
theorem moment589_fast : wMomentFast 512 1344 3328 64 589 gramLines = moment589 := by decide +kernel
noncomputable def momentsBlock165 : List Int := [moment589]
theorem momentsBlock165_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (589+i) gramLines) = momentsBlock165 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock165, moment589_fast]
end Stage8Universal.D512
