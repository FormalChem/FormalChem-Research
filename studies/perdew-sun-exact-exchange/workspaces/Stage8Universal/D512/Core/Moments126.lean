import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 524
theorem moment524_fast : wMomentFast 512 1344 3328 64 524 gramLines = moment524 := by decide +kernel
momentDef 525
theorem moment525_fast : wMomentFast 512 1344 3328 64 525 gramLines = moment525 := by decide +kernel
noncomputable def momentsBlock126 : List Int := [moment524, moment525]
theorem momentsBlock126_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (524+i) gramLines) = momentsBlock126 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock126, moment524_fast, moment525_fast]
end Stage8Universal.D512
