import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 596
theorem moment596_fast : wMomentFast 512 1344 3328 64 596 gramLines = moment596 := by decide +kernel
noncomputable def momentsBlock172 : List Int := [moment596]
theorem momentsBlock172_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (596+i) gramLines) = momentsBlock172 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock172, moment596_fast]
end Stage8Universal.D512
