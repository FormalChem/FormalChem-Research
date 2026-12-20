import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 664
theorem moment664_fast : wMomentFast 512 1344 3328 64 664 gramLines = moment664 := by decide +kernel
noncomputable def momentsBlock240 : List Int := [moment664]
theorem momentsBlock240_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (664+i) gramLines) = momentsBlock240 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock240, moment664_fast]
end Stage8Universal.D512
