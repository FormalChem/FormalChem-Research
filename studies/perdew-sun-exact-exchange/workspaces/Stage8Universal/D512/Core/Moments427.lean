import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 997
theorem moment997_fast : wMomentFast 512 1344 3328 64 997 gramLines = moment997 := by decide +kernel
momentDef 998
theorem moment998_fast : wMomentFast 512 1344 3328 64 998 gramLines = moment998 := by decide +kernel
noncomputable def momentsBlock427 : List Int := [moment997, moment998]
theorem momentsBlock427_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (997+i) gramLines) = momentsBlock427 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock427, moment997_fast, moment998_fast]
end Stage8Universal.D512
