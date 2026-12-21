import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 817
theorem moment817_fast : wMomentFast 512 1344 3328 64 817 gramLines = moment817 := by decide +kernel
momentDef 818
theorem moment818_fast : wMomentFast 512 1344 3328 64 818 gramLines = moment818 := by decide +kernel
noncomputable def momentsBlock337 : List Int := [moment817, moment818]
theorem momentsBlock337_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (817+i) gramLines) = momentsBlock337 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock337, moment817_fast, moment818_fast]
end Stage8Universal.D512
