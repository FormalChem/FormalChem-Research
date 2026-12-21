import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 825
theorem moment825_fast : wMomentFast 512 1344 3328 64 825 gramLines = moment825 := by decide +kernel
momentDef 826
theorem moment826_fast : wMomentFast 512 1344 3328 64 826 gramLines = moment826 := by decide +kernel
noncomputable def momentsBlock341 : List Int := [moment825, moment826]
theorem momentsBlock341_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (825+i) gramLines) = momentsBlock341 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock341, moment825_fast, moment826_fast]
end Stage8Universal.D512
