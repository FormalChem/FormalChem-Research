import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 879
theorem moment879_fast : wMomentFast 512 1344 3328 64 879 gramLines = moment879 := by decide +kernel
momentDef 880
theorem moment880_fast : wMomentFast 512 1344 3328 64 880 gramLines = moment880 := by decide +kernel
noncomputable def momentsBlock368 : List Int := [moment879, moment880]
theorem momentsBlock368_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (879+i) gramLines) = momentsBlock368 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock368, moment879_fast, moment880_fast]
end Stage8Universal.D512
