import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 705
theorem moment705_fast : wMomentFast 512 1344 3328 64 705 gramLines = moment705 := by decide +kernel
momentDef 706
theorem moment706_fast : wMomentFast 512 1344 3328 64 706 gramLines = moment706 := by decide +kernel
noncomputable def momentsBlock281 : List Int := [moment705, moment706]
theorem momentsBlock281_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (705+i) gramLines) = momentsBlock281 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock281, moment705_fast, moment706_fast]
end Stage8Universal.D512
