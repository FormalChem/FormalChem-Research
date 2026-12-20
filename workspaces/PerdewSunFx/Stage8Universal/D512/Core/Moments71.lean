import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 414
theorem moment414_fast : wMomentFast 512 1344 3328 64 414 gramLines = moment414 := by decide +kernel
momentDef 415
theorem moment415_fast : wMomentFast 512 1344 3328 64 415 gramLines = moment415 := by decide +kernel
noncomputable def momentsBlock71 : List Int := [moment414, moment415]
theorem momentsBlock71_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (414+i) gramLines) = momentsBlock71 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock71, moment414_fast, moment415_fast]
end Stage8Universal.D512
