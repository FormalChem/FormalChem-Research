import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 845
theorem moment845_fast : wMomentFast 512 1344 3328 64 845 gramLines = moment845 := by decide +kernel
momentDef 846
theorem moment846_fast : wMomentFast 512 1344 3328 64 846 gramLines = moment846 := by decide +kernel
noncomputable def momentsBlock351 : List Int := [moment845, moment846]
theorem momentsBlock351_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (845+i) gramLines) = momentsBlock351 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock351, moment845_fast, moment846_fast]
end Stage8Universal.D512
