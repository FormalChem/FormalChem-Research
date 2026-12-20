import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 662
theorem moment662_fast : wMomentFast 512 1344 3328 64 662 gramLines = moment662 := by decide +kernel
noncomputable def momentsBlock238 : List Int := [moment662]
theorem momentsBlock238_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (662+i) gramLines) = momentsBlock238 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock238, moment662_fast]
end Stage8Universal.D512
