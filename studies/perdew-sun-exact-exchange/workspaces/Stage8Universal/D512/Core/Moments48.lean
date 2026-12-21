import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 352
theorem moment352_fast : wMomentFast 512 1344 3328 64 352 gramLines = moment352 := by decide +kernel
momentDef 353
theorem moment353_fast : wMomentFast 512 1344 3328 64 353 gramLines = moment353 := by decide +kernel
momentDef 354
theorem moment354_fast : wMomentFast 512 1344 3328 64 354 gramLines = moment354 := by decide +kernel
momentDef 355
theorem moment355_fast : wMomentFast 512 1344 3328 64 355 gramLines = moment355 := by decide +kernel
noncomputable def momentsBlock48 : List Int := [moment352, moment353, moment354, moment355]
theorem momentsBlock48_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (352+i) gramLines) = momentsBlock48 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock48, moment352_fast, moment353_fast, moment354_fast, moment355_fast]
end Stage8Universal.D512
