import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 542
theorem moment542_fast : wMomentFast 512 1344 3328 64 542 gramLines = moment542 := by decide +kernel
momentDef 543
theorem moment543_fast : wMomentFast 512 1344 3328 64 543 gramLines = moment543 := by decide +kernel
noncomputable def momentsBlock135 : List Int := [moment542, moment543]
theorem momentsBlock135_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (542+i) gramLines) = momentsBlock135 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock135, moment542_fast, moment543_fast]
end Stage8Universal.D512
