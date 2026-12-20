import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 875
theorem moment875_fast : wMomentFast 512 1344 3328 64 875 gramLines = moment875 := by decide +kernel
momentDef 876
theorem moment876_fast : wMomentFast 512 1344 3328 64 876 gramLines = moment876 := by decide +kernel
noncomputable def momentsBlock366 : List Int := [moment875, moment876]
theorem momentsBlock366_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (875+i) gramLines) = momentsBlock366 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock366, moment875_fast, moment876_fast]
end Stage8Universal.D512
