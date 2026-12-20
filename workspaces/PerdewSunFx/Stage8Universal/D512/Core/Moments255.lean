import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 679
theorem moment679_fast : wMomentFast 512 1344 3328 64 679 gramLines = moment679 := by decide +kernel
noncomputable def momentsBlock255 : List Int := [moment679]
theorem momentsBlock255_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (679+i) gramLines) = momentsBlock255 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock255, moment679_fast]
end Stage8Universal.D512
