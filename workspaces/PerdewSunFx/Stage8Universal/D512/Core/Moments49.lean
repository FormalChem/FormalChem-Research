import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 356
theorem moment356_fast : wMomentFast 512 1344 3328 64 356 gramLines = moment356 := by decide +kernel
momentDef 357
theorem moment357_fast : wMomentFast 512 1344 3328 64 357 gramLines = moment357 := by decide +kernel
momentDef 358
theorem moment358_fast : wMomentFast 512 1344 3328 64 358 gramLines = moment358 := by decide +kernel
momentDef 359
theorem moment359_fast : wMomentFast 512 1344 3328 64 359 gramLines = moment359 := by decide +kernel
noncomputable def momentsBlock49 : List Int := [moment356, moment357, moment358, moment359]
theorem momentsBlock49_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (356+i) gramLines) = momentsBlock49 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock49, moment356_fast, moment357_fast, moment358_fast, moment359_fast]
end Stage8Universal.D512
