import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 418
theorem moment418_fast : wMomentFast 512 1344 3328 64 418 gramLines = moment418 := by decide +kernel
momentDef 419
theorem moment419_fast : wMomentFast 512 1344 3328 64 419 gramLines = moment419 := by decide +kernel
noncomputable def momentsBlock73 : List Int := [moment418, moment419]
theorem momentsBlock73_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (418+i) gramLines) = momentsBlock73 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock73, moment418_fast, moment419_fast]
end Stage8Universal.D512
