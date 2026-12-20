import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 404
theorem moment404_fast : wMomentFast 512 1344 3328 64 404 gramLines = moment404 := by decide +kernel
momentDef 405
theorem moment405_fast : wMomentFast 512 1344 3328 64 405 gramLines = moment405 := by decide +kernel
noncomputable def momentsBlock66 : List Int := [moment404, moment405]
theorem momentsBlock66_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (404+i) gramLines) = momentsBlock66 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock66, moment404_fast, moment405_fast]
end Stage8Universal.D512
