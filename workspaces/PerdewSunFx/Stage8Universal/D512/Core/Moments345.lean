import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 833
theorem moment833_fast : wMomentFast 512 1344 3328 64 833 gramLines = moment833 := by decide +kernel
momentDef 834
theorem moment834_fast : wMomentFast 512 1344 3328 64 834 gramLines = moment834 := by decide +kernel
noncomputable def momentsBlock345 : List Int := [moment833, moment834]
theorem momentsBlock345_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (833+i) gramLines) = momentsBlock345 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock345, moment833_fast, moment834_fast]
end Stage8Universal.D512
