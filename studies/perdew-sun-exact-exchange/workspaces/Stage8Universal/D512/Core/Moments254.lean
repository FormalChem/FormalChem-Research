import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 678
theorem moment678_fast : wMomentFast 512 1344 3328 64 678 gramLines = moment678 := by decide +kernel
noncomputable def momentsBlock254 : List Int := [moment678]
theorem momentsBlock254_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (678+i) gramLines) = momentsBlock254 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock254, moment678_fast]
end Stage8Universal.D512
