import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 508
theorem moment508_fast : wMomentFast 512 1344 3328 64 508 gramLines = moment508 := by decide +kernel
momentDef 509
theorem moment509_fast : wMomentFast 512 1344 3328 64 509 gramLines = moment509 := by decide +kernel
noncomputable def momentsBlock118 : List Int := [moment508, moment509]
theorem momentsBlock118_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (508+i) gramLines) = momentsBlock118 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock118, moment508_fast, moment509_fast]
end Stage8Universal.D512
