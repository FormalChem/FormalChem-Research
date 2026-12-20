import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 685
theorem moment685_fast : wMomentFast 512 1344 3328 64 685 gramLines = moment685 := by decide +kernel
noncomputable def momentsBlock261 : List Int := [moment685]
theorem momentsBlock261_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (685+i) gramLines) = momentsBlock261 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock261, moment685_fast]
end Stage8Universal.D512
