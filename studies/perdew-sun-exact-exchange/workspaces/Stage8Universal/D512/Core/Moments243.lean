import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 667
theorem moment667_fast : wMomentFast 512 1344 3328 64 667 gramLines = moment667 := by decide +kernel
noncomputable def momentsBlock243 : List Int := [moment667]
theorem momentsBlock243_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (667+i) gramLines) = momentsBlock243 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock243, moment667_fast]
end Stage8Universal.D512
