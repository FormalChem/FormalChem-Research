import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 969
theorem moment969_fast : wMomentFast 512 1344 3328 64 969 gramLines = moment969 := by decide +kernel
momentDef 970
theorem moment970_fast : wMomentFast 512 1344 3328 64 970 gramLines = moment970 := by decide +kernel
noncomputable def momentsBlock413 : List Int := [moment969, moment970]
theorem momentsBlock413_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (969+i) gramLines) = momentsBlock413 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock413, moment969_fast, moment970_fast]
end Stage8Universal.D512
