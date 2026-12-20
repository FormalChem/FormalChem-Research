import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 607
theorem moment607_fast : wMomentFast 512 1344 3328 64 607 gramLines = moment607 := by decide +kernel
noncomputable def momentsBlock183 : List Int := [moment607]
theorem momentsBlock183_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (607+i) gramLines) = momentsBlock183 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock183, moment607_fast]
end Stage8Universal.D512
