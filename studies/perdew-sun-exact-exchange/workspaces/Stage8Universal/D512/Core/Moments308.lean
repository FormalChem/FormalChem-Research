import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 759
theorem moment759_fast : wMomentFast 512 1344 3328 64 759 gramLines = moment759 := by decide +kernel
momentDef 760
theorem moment760_fast : wMomentFast 512 1344 3328 64 760 gramLines = moment760 := by decide +kernel
noncomputable def momentsBlock308 : List Int := [moment759, moment760]
theorem momentsBlock308_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (759+i) gramLines) = momentsBlock308 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock308, moment759_fast, moment760_fast]
end Stage8Universal.D512
