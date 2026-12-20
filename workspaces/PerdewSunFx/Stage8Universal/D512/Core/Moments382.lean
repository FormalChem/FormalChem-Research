import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 907
theorem moment907_fast : wMomentFast 512 1344 3328 64 907 gramLines = moment907 := by decide +kernel
momentDef 908
theorem moment908_fast : wMomentFast 512 1344 3328 64 908 gramLines = moment908 := by decide +kernel
noncomputable def momentsBlock382 : List Int := [moment907, moment908]
theorem momentsBlock382_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (907+i) gramLines) = momentsBlock382 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock382, moment907_fast, moment908_fast]
end Stage8Universal.D512
