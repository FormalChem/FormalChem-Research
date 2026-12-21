import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 699
theorem moment699_fast : wMomentFast 512 1344 3328 64 699 gramLines = moment699 := by decide +kernel
noncomputable def momentsBlock275 : List Int := [moment699]
theorem momentsBlock275_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (699+i) gramLines) = momentsBlock275 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock275, moment699_fast]
end Stage8Universal.D512
