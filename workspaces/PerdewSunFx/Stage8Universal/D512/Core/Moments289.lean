import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 721
theorem moment721_fast : wMomentFast 512 1344 3328 64 721 gramLines = moment721 := by decide +kernel
momentDef 722
theorem moment722_fast : wMomentFast 512 1344 3328 64 722 gramLines = moment722 := by decide +kernel
noncomputable def momentsBlock289 : List Int := [moment721, moment722]
theorem momentsBlock289_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (721+i) gramLines) = momentsBlock289 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock289, moment721_fast, moment722_fast]
end Stage8Universal.D512
