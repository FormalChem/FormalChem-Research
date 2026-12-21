import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 733
theorem moment733_fast : wMomentFast 512 1344 3328 64 733 gramLines = moment733 := by decide +kernel
momentDef 734
theorem moment734_fast : wMomentFast 512 1344 3328 64 734 gramLines = moment734 := by decide +kernel
noncomputable def momentsBlock295 : List Int := [moment733, moment734]
theorem momentsBlock295_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (733+i) gramLines) = momentsBlock295 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock295, moment733_fast, moment734_fast]
end Stage8Universal.D512
