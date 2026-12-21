import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 336
theorem moment336_fast : wMomentFast 512 1344 3328 64 336 gramLines = moment336 := by decide +kernel
momentDef 337
theorem moment337_fast : wMomentFast 512 1344 3328 64 337 gramLines = moment337 := by decide +kernel
momentDef 338
theorem moment338_fast : wMomentFast 512 1344 3328 64 338 gramLines = moment338 := by decide +kernel
momentDef 339
theorem moment339_fast : wMomentFast 512 1344 3328 64 339 gramLines = moment339 := by decide +kernel
noncomputable def momentsBlock44 : List Int := [moment336, moment337, moment338, moment339]
theorem momentsBlock44_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (336+i) gramLines) = momentsBlock44 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock44, moment336_fast, moment337_fast, moment338_fast, moment339_fast]
end Stage8Universal.D512
