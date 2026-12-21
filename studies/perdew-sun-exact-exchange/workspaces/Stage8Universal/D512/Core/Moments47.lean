import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 348
theorem moment348_fast : wMomentFast 512 1344 3328 64 348 gramLines = moment348 := by decide +kernel
momentDef 349
theorem moment349_fast : wMomentFast 512 1344 3328 64 349 gramLines = moment349 := by decide +kernel
momentDef 350
theorem moment350_fast : wMomentFast 512 1344 3328 64 350 gramLines = moment350 := by decide +kernel
momentDef 351
theorem moment351_fast : wMomentFast 512 1344 3328 64 351 gramLines = moment351 := by decide +kernel
noncomputable def momentsBlock47 : List Int := [moment348, moment349, moment350, moment351]
theorem momentsBlock47_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (348+i) gramLines) = momentsBlock47 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock47, moment348_fast, moment349_fast, moment350_fast, moment351_fast]
end Stage8Universal.D512
