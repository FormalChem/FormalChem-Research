import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 613
theorem moment613_fast : wMomentFast 512 1344 3328 64 613 gramLines = moment613 := by decide +kernel
noncomputable def momentsBlock189 : List Int := [moment613]
theorem momentsBlock189_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (613+i) gramLines) = momentsBlock189 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock189, moment613_fast]
end Stage8Universal.D512
