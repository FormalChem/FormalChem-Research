import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 634
theorem moment634_fast : wMomentFast 512 1344 3328 64 634 gramLines = moment634 := by decide +kernel
noncomputable def momentsBlock210 : List Int := [moment634]
theorem momentsBlock210_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (634+i) gramLines) = momentsBlock210 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock210, moment634_fast]
end Stage8Universal.D512
