import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 424
theorem moment424_fast : wMomentFast 512 1344 3328 64 424 gramLines = moment424 := by decide +kernel
momentDef 425
theorem moment425_fast : wMomentFast 512 1344 3328 64 425 gramLines = moment425 := by decide +kernel
noncomputable def momentsBlock76 : List Int := [moment424, moment425]
theorem momentsBlock76_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (424+i) gramLines) = momentsBlock76 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock76, moment424_fast, moment425_fast]
end Stage8Universal.D512
