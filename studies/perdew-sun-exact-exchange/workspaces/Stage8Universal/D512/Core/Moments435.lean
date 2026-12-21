import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1013
theorem moment1013_fast : wMomentFast 512 1344 3328 64 1013 gramLines = moment1013 := by decide +kernel
momentDef 1014
theorem moment1014_fast : wMomentFast 512 1344 3328 64 1014 gramLines = moment1014 := by decide +kernel
noncomputable def momentsBlock435 : List Int := [moment1013, moment1014]
theorem momentsBlock435_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1013+i) gramLines) = momentsBlock435 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock435, moment1013_fast, moment1014_fast]
end Stage8Universal.D512
