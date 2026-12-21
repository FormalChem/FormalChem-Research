import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 811
theorem moment811_fast : wMomentFast 512 1344 3328 64 811 gramLines = moment811 := by decide +kernel
momentDef 812
theorem moment812_fast : wMomentFast 512 1344 3328 64 812 gramLines = moment812 := by decide +kernel
noncomputable def momentsBlock334 : List Int := [moment811, moment812]
theorem momentsBlock334_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (811+i) gramLines) = momentsBlock334 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock334, moment811_fast, moment812_fast]
end Stage8Universal.D512
