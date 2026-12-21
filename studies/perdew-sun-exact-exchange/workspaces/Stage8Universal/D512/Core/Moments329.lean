import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 801
theorem moment801_fast : wMomentFast 512 1344 3328 64 801 gramLines = moment801 := by decide +kernel
momentDef 802
theorem moment802_fast : wMomentFast 512 1344 3328 64 802 gramLines = moment802 := by decide +kernel
noncomputable def momentsBlock329 : List Int := [moment801, moment802]
theorem momentsBlock329_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (801+i) gramLines) = momentsBlock329 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock329, moment801_fast, moment802_fast]
end Stage8Universal.D512
