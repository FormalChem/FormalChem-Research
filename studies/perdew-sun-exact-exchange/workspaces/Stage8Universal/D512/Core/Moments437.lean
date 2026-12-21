import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1017
theorem moment1017_fast : wMomentFast 512 1344 3328 64 1017 gramLines = moment1017 := by decide +kernel
momentDef 1018
theorem moment1018_fast : wMomentFast 512 1344 3328 64 1018 gramLines = moment1018 := by decide +kernel
noncomputable def momentsBlock437 : List Int := [moment1017, moment1018]
theorem momentsBlock437_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1017+i) gramLines) = momentsBlock437 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock437, moment1017_fast, moment1018_fast]
end Stage8Universal.D512
