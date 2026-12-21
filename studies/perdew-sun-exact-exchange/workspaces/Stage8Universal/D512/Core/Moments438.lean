import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1019
theorem moment1019_fast : wMomentFast 512 1344 3328 64 1019 gramLines = moment1019 := by decide +kernel
momentDef 1020
theorem moment1020_fast : wMomentFast 512 1344 3328 64 1020 gramLines = moment1020 := by decide +kernel
noncomputable def momentsBlock438 : List Int := [moment1019, moment1020]
theorem momentsBlock438_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1019+i) gramLines) = momentsBlock438 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock438, moment1019_fast, moment1020_fast]
end Stage8Universal.D512
