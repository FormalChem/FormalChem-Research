import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 583
theorem moment583_fast : wMomentFast 512 1344 3328 64 583 gramLines = moment583 := by decide +kernel
noncomputable def momentsBlock159 : List Int := [moment583]
theorem momentsBlock159_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (583+i) gramLines) = momentsBlock159 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock159, moment583_fast]
end Stage8Universal.D512
