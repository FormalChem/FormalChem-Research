import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 739
theorem moment739_fast : wMomentFast 512 1344 3328 64 739 gramLines = moment739 := by decide +kernel
momentDef 740
theorem moment740_fast : wMomentFast 512 1344 3328 64 740 gramLines = moment740 := by decide +kernel
noncomputable def momentsBlock298 : List Int := [moment739, moment740]
theorem momentsBlock298_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (739+i) gramLines) = momentsBlock298 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock298, moment739_fast, moment740_fast]
end Stage8Universal.D512
