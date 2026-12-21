import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 490
theorem moment490_fast : wMomentFast 512 1344 3328 64 490 gramLines = moment490 := by decide +kernel
momentDef 491
theorem moment491_fast : wMomentFast 512 1344 3328 64 491 gramLines = moment491 := by decide +kernel
noncomputable def momentsBlock109 : List Int := [moment490, moment491]
theorem momentsBlock109_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (490+i) gramLines) = momentsBlock109 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock109, moment490_fast, moment491_fast]
end Stage8Universal.D512
