import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 677
theorem moment677_fast : wMomentFast 512 1344 3328 64 677 gramLines = moment677 := by decide +kernel
noncomputable def momentsBlock253 : List Int := [moment677]
theorem momentsBlock253_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (677+i) gramLines) = momentsBlock253 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock253, moment677_fast]
end Stage8Universal.D512
