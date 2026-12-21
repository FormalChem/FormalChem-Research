import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 452
theorem moment452_fast : wMomentFast 512 1344 3328 64 452 gramLines = moment452 := by decide +kernel
momentDef 453
theorem moment453_fast : wMomentFast 512 1344 3328 64 453 gramLines = moment453 := by decide +kernel
noncomputable def momentsBlock90 : List Int := [moment452, moment453]
theorem momentsBlock90_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (452+i) gramLines) = momentsBlock90 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock90, moment452_fast, moment453_fast]
end Stage8Universal.D512
