import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 696
theorem moment696_fast : wMomentFast 512 1344 3328 64 696 gramLines = moment696 := by decide +kernel
noncomputable def momentsBlock272 : List Int := [moment696]
theorem momentsBlock272_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (696+i) gramLines) = momentsBlock272 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock272, moment696_fast]
end Stage8Universal.D512
