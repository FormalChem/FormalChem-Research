import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 526
theorem moment526_fast : wMomentFast 512 1344 3328 64 526 gramLines = moment526 := by decide +kernel
momentDef 527
theorem moment527_fast : wMomentFast 512 1344 3328 64 527 gramLines = moment527 := by decide +kernel
noncomputable def momentsBlock127 : List Int := [moment526, moment527]
theorem momentsBlock127_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (526+i) gramLines) = momentsBlock127 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock127, moment526_fast, moment527_fast]
end Stage8Universal.D512
