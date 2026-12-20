import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 528
theorem moment528_fast : wMomentFast 512 1344 3328 64 528 gramLines = moment528 := by decide +kernel
momentDef 529
theorem moment529_fast : wMomentFast 512 1344 3328 64 529 gramLines = moment529 := by decide +kernel
noncomputable def momentsBlock128 : List Int := [moment528, moment529]
theorem momentsBlock128_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (528+i) gramLines) = momentsBlock128 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock128, moment528_fast, moment529_fast]
end Stage8Universal.D512
