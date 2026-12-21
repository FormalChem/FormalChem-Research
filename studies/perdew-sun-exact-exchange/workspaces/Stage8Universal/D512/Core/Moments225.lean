import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 649
theorem moment649_fast : wMomentFast 512 1344 3328 64 649 gramLines = moment649 := by decide +kernel
noncomputable def momentsBlock225 : List Int := [moment649]
theorem momentsBlock225_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (649+i) gramLines) = momentsBlock225 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock225, moment649_fast]
end Stage8Universal.D512
