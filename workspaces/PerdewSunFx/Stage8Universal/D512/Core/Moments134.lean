import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 540
theorem moment540_fast : wMomentFast 512 1344 3328 64 540 gramLines = moment540 := by decide +kernel
momentDef 541
theorem moment541_fast : wMomentFast 512 1344 3328 64 541 gramLines = moment541 := by decide +kernel
noncomputable def momentsBlock134 : List Int := [moment540, moment541]
theorem momentsBlock134_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (540+i) gramLines) = momentsBlock134 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock134, moment540_fast, moment541_fast]
end Stage8Universal.D512
