import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 440
theorem moment440_fast : wMomentFast 512 1344 3328 64 440 gramLines = moment440 := by decide +kernel
momentDef 441
theorem moment441_fast : wMomentFast 512 1344 3328 64 441 gramLines = moment441 := by decide +kernel
noncomputable def momentsBlock84 : List Int := [moment440, moment441]
theorem momentsBlock84_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (440+i) gramLines) = momentsBlock84 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock84, moment440_fast, moment441_fast]
end Stage8Universal.D512
