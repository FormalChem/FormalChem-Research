import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1009
theorem moment1009_fast : wMomentFast 512 1344 3328 64 1009 gramLines = moment1009 := by decide +kernel
momentDef 1010
theorem moment1010_fast : wMomentFast 512 1344 3328 64 1010 gramLines = moment1010 := by decide +kernel
noncomputable def momentsBlock433 : List Int := [moment1009, moment1010]
theorem momentsBlock433_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1009+i) gramLines) = momentsBlock433 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock433, moment1009_fast, moment1010_fast]
end Stage8Universal.D512
