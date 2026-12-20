import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 773
theorem moment773_fast : wMomentFast 512 1344 3328 64 773 gramLines = moment773 := by decide +kernel
momentDef 774
theorem moment774_fast : wMomentFast 512 1344 3328 64 774 gramLines = moment774 := by decide +kernel
noncomputable def momentsBlock315 : List Int := [moment773, moment774]
theorem momentsBlock315_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (773+i) gramLines) = momentsBlock315 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock315, moment773_fast, moment774_fast]
end Stage8Universal.D512
