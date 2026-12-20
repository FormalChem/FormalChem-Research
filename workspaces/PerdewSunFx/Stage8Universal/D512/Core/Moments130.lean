import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 532
theorem moment532_fast : wMomentFast 512 1344 3328 64 532 gramLines = moment532 := by decide +kernel
momentDef 533
theorem moment533_fast : wMomentFast 512 1344 3328 64 533 gramLines = moment533 := by decide +kernel
noncomputable def momentsBlock130 : List Int := [moment532, moment533]
theorem momentsBlock130_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (532+i) gramLines) = momentsBlock130 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock130, moment532_fast, moment533_fast]
end Stage8Universal.D512
