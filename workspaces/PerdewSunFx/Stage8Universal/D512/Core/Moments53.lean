import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 372
theorem moment372_fast : wMomentFast 512 1344 3328 64 372 gramLines = moment372 := by decide +kernel
momentDef 373
theorem moment373_fast : wMomentFast 512 1344 3328 64 373 gramLines = moment373 := by decide +kernel
momentDef 374
theorem moment374_fast : wMomentFast 512 1344 3328 64 374 gramLines = moment374 := by decide +kernel
momentDef 375
theorem moment375_fast : wMomentFast 512 1344 3328 64 375 gramLines = moment375 := by decide +kernel
noncomputable def momentsBlock53 : List Int := [moment372, moment373, moment374, moment375]
theorem momentsBlock53_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (372+i) gramLines) = momentsBlock53 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock53, moment372_fast, moment373_fast, moment374_fast, moment375_fast]
end Stage8Universal.D512
