import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 412
theorem moment412_fast : wMomentFast 512 1344 3328 64 412 gramLines = moment412 := by decide +kernel
momentDef 413
theorem moment413_fast : wMomentFast 512 1344 3328 64 413 gramLines = moment413 := by decide +kernel
noncomputable def momentsBlock70 : List Int := [moment412, moment413]
theorem momentsBlock70_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (412+i) gramLines) = momentsBlock70 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock70, moment412_fast, moment413_fast]
end Stage8Universal.D512
