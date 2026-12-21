import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 594
theorem moment594_fast : wMomentFast 512 1344 3328 64 594 gramLines = moment594 := by decide +kernel
noncomputable def momentsBlock170 : List Int := [moment594]
theorem momentsBlock170_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (594+i) gramLines) = momentsBlock170 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock170, moment594_fast]
end Stage8Universal.D512
