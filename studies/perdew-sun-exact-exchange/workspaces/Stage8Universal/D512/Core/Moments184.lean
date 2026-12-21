import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 608
theorem moment608_fast : wMomentFast 512 1344 3328 64 608 gramLines = moment608 := by decide +kernel
noncomputable def momentsBlock184 : List Int := [moment608]
theorem momentsBlock184_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (608+i) gramLines) = momentsBlock184 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock184, moment608_fast]
end Stage8Universal.D512
