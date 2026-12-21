import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 751
theorem moment751_fast : wMomentFast 512 1344 3328 64 751 gramLines = moment751 := by decide +kernel
momentDef 752
theorem moment752_fast : wMomentFast 512 1344 3328 64 752 gramLines = moment752 := by decide +kernel
noncomputable def momentsBlock304 : List Int := [moment751, moment752]
theorem momentsBlock304_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (751+i) gramLines) = momentsBlock304 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock304, moment751_fast, moment752_fast]
end Stage8Universal.D512
