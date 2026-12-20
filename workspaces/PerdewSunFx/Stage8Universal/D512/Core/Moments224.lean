import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 648
theorem moment648_fast : wMomentFast 512 1344 3328 64 648 gramLines = moment648 := by decide +kernel
noncomputable def momentsBlock224 : List Int := [moment648]
theorem momentsBlock224_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (648+i) gramLines) = momentsBlock224 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock224, moment648_fast]
end Stage8Universal.D512
