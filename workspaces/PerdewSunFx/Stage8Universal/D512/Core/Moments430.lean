import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1003
theorem moment1003_fast : wMomentFast 512 1344 3328 64 1003 gramLines = moment1003 := by decide +kernel
momentDef 1004
theorem moment1004_fast : wMomentFast 512 1344 3328 64 1004 gramLines = moment1004 := by decide +kernel
noncomputable def momentsBlock430 : List Int := [moment1003, moment1004]
theorem momentsBlock430_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1003+i) gramLines) = momentsBlock430 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock430, moment1003_fast, moment1004_fast]
end Stage8Universal.D512
