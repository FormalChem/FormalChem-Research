import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 598
theorem moment598_fast : wMomentFast 512 1344 3328 64 598 gramLines = moment598 := by decide +kernel
noncomputable def momentsBlock174 : List Int := [moment598]
theorem momentsBlock174_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (598+i) gramLines) = momentsBlock174 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock174, moment598_fast]
end Stage8Universal.D512
