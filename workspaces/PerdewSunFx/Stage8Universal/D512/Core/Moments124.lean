import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 520
theorem moment520_fast : wMomentFast 512 1344 3328 64 520 gramLines = moment520 := by decide +kernel
momentDef 521
theorem moment521_fast : wMomentFast 512 1344 3328 64 521 gramLines = moment521 := by decide +kernel
noncomputable def momentsBlock124 : List Int := [moment520, moment521]
theorem momentsBlock124_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (520+i) gramLines) = momentsBlock124 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock124, moment520_fast, moment521_fast]
end Stage8Universal.D512
