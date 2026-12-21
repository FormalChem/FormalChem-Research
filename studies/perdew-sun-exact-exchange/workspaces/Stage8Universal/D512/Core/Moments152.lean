import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 576
theorem moment576_fast : wMomentFast 512 1344 3328 64 576 gramLines = moment576 := by decide +kernel
noncomputable def momentsBlock152 : List Int := [moment576]
theorem momentsBlock152_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (576+i) gramLines) = momentsBlock152 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock152, moment576_fast]
end Stage8Universal.D512
