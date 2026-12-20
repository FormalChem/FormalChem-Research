import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 376
theorem moment376_fast : wMomentFast 512 1344 3328 64 376 gramLines = moment376 := by decide +kernel
momentDef 377
theorem moment377_fast : wMomentFast 512 1344 3328 64 377 gramLines = moment377 := by decide +kernel
momentDef 378
theorem moment378_fast : wMomentFast 512 1344 3328 64 378 gramLines = moment378 := by decide +kernel
momentDef 379
theorem moment379_fast : wMomentFast 512 1344 3328 64 379 gramLines = moment379 := by decide +kernel
noncomputable def momentsBlock54 : List Int := [moment376, moment377, moment378, moment379]
theorem momentsBlock54_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (376+i) gramLines) = momentsBlock54 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock54, moment376_fast, moment377_fast, moment378_fast, moment379_fast]
end Stage8Universal.D512
