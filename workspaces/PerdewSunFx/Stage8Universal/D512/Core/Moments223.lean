import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 647
theorem moment647_fast : wMomentFast 512 1344 3328 64 647 gramLines = moment647 := by decide +kernel
noncomputable def momentsBlock223 : List Int := [moment647]
theorem momentsBlock223_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (647+i) gramLines) = momentsBlock223 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock223, moment647_fast]
end Stage8Universal.D512
