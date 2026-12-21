import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 324
theorem moment324_fast : wMomentFast 512 1344 3328 64 324 gramLines = moment324 := by decide +kernel
momentDef 325
theorem moment325_fast : wMomentFast 512 1344 3328 64 325 gramLines = moment325 := by decide +kernel
momentDef 326
theorem moment326_fast : wMomentFast 512 1344 3328 64 326 gramLines = moment326 := by decide +kernel
momentDef 327
theorem moment327_fast : wMomentFast 512 1344 3328 64 327 gramLines = moment327 := by decide +kernel
noncomputable def momentsBlock41 : List Int := [moment324, moment325, moment326, moment327]
theorem momentsBlock41_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (324+i) gramLines) = momentsBlock41 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock41, moment324_fast, moment325_fast, moment326_fast, moment327_fast]
end Stage8Universal.D512
