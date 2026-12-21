import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 390
theorem moment390_fast : wMomentFast 512 1344 3328 64 390 gramLines = moment390 := by decide +kernel
momentDef 391
theorem moment391_fast : wMomentFast 512 1344 3328 64 391 gramLines = moment391 := by decide +kernel
noncomputable def momentsBlock59 : List Int := [moment390, moment391]
theorem momentsBlock59_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (390+i) gramLines) = momentsBlock59 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock59, moment390_fast, moment391_fast]
end Stage8Universal.D512
