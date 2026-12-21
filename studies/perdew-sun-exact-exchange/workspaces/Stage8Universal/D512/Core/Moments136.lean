import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 544
theorem moment544_fast : wMomentFast 512 1344 3328 64 544 gramLines = moment544 := by decide +kernel
momentDef 545
theorem moment545_fast : wMomentFast 512 1344 3328 64 545 gramLines = moment545 := by decide +kernel
noncomputable def momentsBlock136 : List Int := [moment544, moment545]
theorem momentsBlock136_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (544+i) gramLines) = momentsBlock136 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock136, moment544_fast, moment545_fast]
end Stage8Universal.D512
