import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 991
theorem moment991_fast : wMomentFast 512 1344 3328 64 991 gramLines = moment991 := by decide +kernel
momentDef 992
theorem moment992_fast : wMomentFast 512 1344 3328 64 992 gramLines = moment992 := by decide +kernel
noncomputable def momentsBlock424 : List Int := [moment991, moment992]
theorem momentsBlock424_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (991+i) gramLines) = momentsBlock424 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock424, moment991_fast, moment992_fast]
end Stage8Universal.D512
