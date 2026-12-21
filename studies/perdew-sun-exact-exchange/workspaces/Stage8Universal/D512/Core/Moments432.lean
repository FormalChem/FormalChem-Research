import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1007
theorem moment1007_fast : wMomentFast 512 1344 3328 64 1007 gramLines = moment1007 := by decide +kernel
momentDef 1008
theorem moment1008_fast : wMomentFast 512 1344 3328 64 1008 gramLines = moment1008 := by decide +kernel
noncomputable def momentsBlock432 : List Int := [moment1007, moment1008]
theorem momentsBlock432_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1007+i) gramLines) = momentsBlock432 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock432, moment1007_fast, moment1008_fast]
end Stage8Universal.D512
