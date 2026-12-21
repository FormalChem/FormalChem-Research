import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 316
theorem moment316_fast : wMomentFast 512 1344 3328 64 316 gramLines = moment316 := by decide +kernel
momentDef 317
theorem moment317_fast : wMomentFast 512 1344 3328 64 317 gramLines = moment317 := by decide +kernel
momentDef 318
theorem moment318_fast : wMomentFast 512 1344 3328 64 318 gramLines = moment318 := by decide +kernel
momentDef 319
theorem moment319_fast : wMomentFast 512 1344 3328 64 319 gramLines = moment319 := by decide +kernel
noncomputable def momentsBlock39 : List Int := [moment316, moment317, moment318, moment319]
theorem momentsBlock39_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (316+i) gramLines) = momentsBlock39 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock39, moment316_fast, moment317_fast, moment318_fast, moment319_fast]
end Stage8Universal.D512
