import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 562
theorem moment562_fast : wMomentFast 512 1344 3328 64 562 gramLines = moment562 := by decide +kernel
momentDef 563
theorem moment563_fast : wMomentFast 512 1344 3328 64 563 gramLines = moment563 := by decide +kernel
noncomputable def momentsBlock145 : List Int := [moment562, moment563]
theorem momentsBlock145_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (562+i) gramLines) = momentsBlock145 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock145, moment562_fast, moment563_fast]
end Stage8Universal.D512
