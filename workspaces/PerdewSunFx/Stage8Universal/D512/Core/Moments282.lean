import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 707
theorem moment707_fast : wMomentFast 512 1344 3328 64 707 gramLines = moment707 := by decide +kernel
momentDef 708
theorem moment708_fast : wMomentFast 512 1344 3328 64 708 gramLines = moment708 := by decide +kernel
noncomputable def momentsBlock282 : List Int := [moment707, moment708]
theorem momentsBlock282_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (707+i) gramLines) = momentsBlock282 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock282, moment707_fast, moment708_fast]
end Stage8Universal.D512
