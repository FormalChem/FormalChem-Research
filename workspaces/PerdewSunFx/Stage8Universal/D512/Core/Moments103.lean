import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 478
theorem moment478_fast : wMomentFast 512 1344 3328 64 478 gramLines = moment478 := by decide +kernel
momentDef 479
theorem moment479_fast : wMomentFast 512 1344 3328 64 479 gramLines = moment479 := by decide +kernel
noncomputable def momentsBlock103 : List Int := [moment478, moment479]
theorem momentsBlock103_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (478+i) gramLines) = momentsBlock103 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock103, moment478_fast, moment479_fast]
end Stage8Universal.D512
