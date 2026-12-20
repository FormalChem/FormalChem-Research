import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 909
theorem moment909_fast : wMomentFast 512 1344 3328 64 909 gramLines = moment909 := by decide +kernel
momentDef 910
theorem moment910_fast : wMomentFast 512 1344 3328 64 910 gramLines = moment910 := by decide +kernel
noncomputable def momentsBlock383 : List Int := [moment909, moment910]
theorem momentsBlock383_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (909+i) gramLines) = momentsBlock383 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock383, moment909_fast, moment910_fast]
end Stage8Universal.D512
