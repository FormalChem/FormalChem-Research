import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 869
theorem moment869_fast : wMomentFast 512 1344 3328 64 869 gramLines = moment869 := by decide +kernel
momentDef 870
theorem moment870_fast : wMomentFast 512 1344 3328 64 870 gramLines = moment870 := by decide +kernel
noncomputable def momentsBlock363 : List Int := [moment869, moment870]
theorem momentsBlock363_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (869+i) gramLines) = momentsBlock363 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock363, moment869_fast, moment870_fast]
end Stage8Universal.D512
