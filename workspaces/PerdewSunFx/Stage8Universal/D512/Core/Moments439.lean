import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1021
theorem moment1021_fast : wMomentFast 512 1344 3328 64 1021 gramLines = moment1021 := by decide +kernel
momentDef 1022
theorem moment1022_fast : wMomentFast 512 1344 3328 64 1022 gramLines = moment1022 := by decide +kernel
noncomputable def momentsBlock439 : List Int := [moment1021, moment1022]
theorem momentsBlock439_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1021+i) gramLines) = momentsBlock439 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock439, moment1021_fast, moment1022_fast]
end Stage8Universal.D512
