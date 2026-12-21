import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 641
theorem moment641_fast : wMomentFast 512 1344 3328 64 641 gramLines = moment641 := by decide +kernel
noncomputable def momentsBlock217 : List Int := [moment641]
theorem momentsBlock217_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (641+i) gramLines) = momentsBlock217 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock217, moment641_fast]
end Stage8Universal.D512
