import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 510
theorem moment510_fast : wMomentFast 512 1344 3328 64 510 gramLines = moment510 := by decide +kernel
momentDef 511
theorem moment511_fast : wMomentFast 512 1344 3328 64 511 gramLines = moment511 := by decide +kernel
noncomputable def momentsBlock119 : List Int := [moment510, moment511]
theorem momentsBlock119_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (510+i) gramLines) = momentsBlock119 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock119, moment510_fast, moment511_fast]
end Stage8Universal.D512
