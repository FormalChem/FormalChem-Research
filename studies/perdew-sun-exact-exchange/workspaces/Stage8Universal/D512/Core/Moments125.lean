import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 522
theorem moment522_fast : wMomentFast 512 1344 3328 64 522 gramLines = moment522 := by decide +kernel
momentDef 523
theorem moment523_fast : wMomentFast 512 1344 3328 64 523 gramLines = moment523 := by decide +kernel
noncomputable def momentsBlock125 : List Int := [moment522, moment523]
theorem momentsBlock125_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (522+i) gramLines) = momentsBlock125 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock125, moment522_fast, moment523_fast]
end Stage8Universal.D512
