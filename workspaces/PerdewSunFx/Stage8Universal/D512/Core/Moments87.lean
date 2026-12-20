import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 446
theorem moment446_fast : wMomentFast 512 1344 3328 64 446 gramLines = moment446 := by decide +kernel
momentDef 447
theorem moment447_fast : wMomentFast 512 1344 3328 64 447 gramLines = moment447 := by decide +kernel
noncomputable def momentsBlock87 : List Int := [moment446, moment447]
theorem momentsBlock87_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (446+i) gramLines) = momentsBlock87 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock87, moment446_fast, moment447_fast]
end Stage8Universal.D512
