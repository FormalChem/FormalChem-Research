import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 668
theorem moment668_fast : wMomentFast 512 1344 3328 64 668 gramLines = moment668 := by decide +kernel
noncomputable def momentsBlock244 : List Int := [moment668]
theorem momentsBlock244_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (668+i) gramLines) = momentsBlock244 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock244, moment668_fast]
end Stage8Universal.D512
