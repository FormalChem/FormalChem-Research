import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 284
theorem moment284_fast : wMomentFast 512 1344 3328 64 284 gramLines = moment284 := by decide +kernel
momentDef 285
theorem moment285_fast : wMomentFast 512 1344 3328 64 285 gramLines = moment285 := by decide +kernel
momentDef 286
theorem moment286_fast : wMomentFast 512 1344 3328 64 286 gramLines = moment286 := by decide +kernel
momentDef 287
theorem moment287_fast : wMomentFast 512 1344 3328 64 287 gramLines = moment287 := by decide +kernel
noncomputable def momentsBlock31 : List Int := [moment284, moment285, moment286, moment287]
theorem momentsBlock31_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (284+i) gramLines) = momentsBlock31 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock31, moment284_fast, moment285_fast, moment286_fast, moment287_fast]
end Stage8Universal.D512
