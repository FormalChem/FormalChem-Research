import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 472
theorem moment472_fast : wMomentFast 512 1344 3328 64 472 gramLines = moment472 := by decide +kernel
momentDef 473
theorem moment473_fast : wMomentFast 512 1344 3328 64 473 gramLines = moment473 := by decide +kernel
noncomputable def momentsBlock100 : List Int := [moment472, moment473]
theorem momentsBlock100_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (472+i) gramLines) = momentsBlock100 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock100, moment472_fast, moment473_fast]
end Stage8Universal.D512
