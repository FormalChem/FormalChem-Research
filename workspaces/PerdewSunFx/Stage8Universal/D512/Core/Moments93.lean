import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 458
theorem moment458_fast : wMomentFast 512 1344 3328 64 458 gramLines = moment458 := by decide +kernel
momentDef 459
theorem moment459_fast : wMomentFast 512 1344 3328 64 459 gramLines = moment459 := by decide +kernel
noncomputable def momentsBlock93 : List Int := [moment458, moment459]
theorem momentsBlock93_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (458+i) gramLines) = momentsBlock93 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock93, moment458_fast, moment459_fast]
end Stage8Universal.D512
