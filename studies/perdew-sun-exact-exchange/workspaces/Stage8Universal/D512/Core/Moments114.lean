import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 500
theorem moment500_fast : wMomentFast 512 1344 3328 64 500 gramLines = moment500 := by decide +kernel
momentDef 501
theorem moment501_fast : wMomentFast 512 1344 3328 64 501 gramLines = moment501 := by decide +kernel
noncomputable def momentsBlock114 : List Int := [moment500, moment501]
theorem momentsBlock114_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (500+i) gramLines) = momentsBlock114 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock114, moment500_fast, moment501_fast]
end Stage8Universal.D512
