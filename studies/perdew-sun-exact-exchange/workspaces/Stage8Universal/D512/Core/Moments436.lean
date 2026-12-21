import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1015
theorem moment1015_fast : wMomentFast 512 1344 3328 64 1015 gramLines = moment1015 := by decide +kernel
momentDef 1016
theorem moment1016_fast : wMomentFast 512 1344 3328 64 1016 gramLines = moment1016 := by decide +kernel
noncomputable def momentsBlock436 : List Int := [moment1015, moment1016]
theorem momentsBlock436_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1015+i) gramLines) = momentsBlock436 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock436, moment1015_fast, moment1016_fast]
end Stage8Universal.D512
