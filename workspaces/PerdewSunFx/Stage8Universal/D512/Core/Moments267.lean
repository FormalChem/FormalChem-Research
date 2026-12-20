import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 691
theorem moment691_fast : wMomentFast 512 1344 3328 64 691 gramLines = moment691 := by decide +kernel
noncomputable def momentsBlock267 : List Int := [moment691]
theorem momentsBlock267_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (691+i) gramLines) = momentsBlock267 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock267, moment691_fast]
end Stage8Universal.D512
