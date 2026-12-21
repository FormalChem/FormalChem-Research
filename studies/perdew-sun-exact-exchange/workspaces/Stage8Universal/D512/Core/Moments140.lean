import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 552
theorem moment552_fast : wMomentFast 512 1344 3328 64 552 gramLines = moment552 := by decide +kernel
momentDef 553
theorem moment553_fast : wMomentFast 512 1344 3328 64 553 gramLines = moment553 := by decide +kernel
noncomputable def momentsBlock140 : List Int := [moment552, moment553]
theorem momentsBlock140_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (552+i) gramLines) = momentsBlock140 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock140, moment552_fast, moment553_fast]
end Stage8Universal.D512
