import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 312
theorem moment312_fast : wMomentFast 512 1344 3328 64 312 gramLines = moment312 := by decide +kernel
momentDef 313
theorem moment313_fast : wMomentFast 512 1344 3328 64 313 gramLines = moment313 := by decide +kernel
momentDef 314
theorem moment314_fast : wMomentFast 512 1344 3328 64 314 gramLines = moment314 := by decide +kernel
momentDef 315
theorem moment315_fast : wMomentFast 512 1344 3328 64 315 gramLines = moment315 := by decide +kernel
noncomputable def momentsBlock38 : List Int := [moment312, moment313, moment314, moment315]
theorem momentsBlock38_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (312+i) gramLines) = momentsBlock38 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock38, moment312_fast, moment313_fast, moment314_fast, moment315_fast]
end Stage8Universal.D512
