import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 394
theorem moment394_fast : wMomentFast 512 1344 3328 64 394 gramLines = moment394 := by decide +kernel
momentDef 395
theorem moment395_fast : wMomentFast 512 1344 3328 64 395 gramLines = moment395 := by decide +kernel
noncomputable def momentsBlock61 : List Int := [moment394, moment395]
theorem momentsBlock61_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (394+i) gramLines) = momentsBlock61 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock61, moment394_fast, moment395_fast]
end Stage8Universal.D512
