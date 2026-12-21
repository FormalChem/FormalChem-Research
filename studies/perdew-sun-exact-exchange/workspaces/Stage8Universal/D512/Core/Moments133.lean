import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 538
theorem moment538_fast : wMomentFast 512 1344 3328 64 538 gramLines = moment538 := by decide +kernel
momentDef 539
theorem moment539_fast : wMomentFast 512 1344 3328 64 539 gramLines = moment539 := by decide +kernel
noncomputable def momentsBlock133 : List Int := [moment538, moment539]
theorem momentsBlock133_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (538+i) gramLines) = momentsBlock133 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock133, moment538_fast, moment539_fast]
end Stage8Universal.D512
