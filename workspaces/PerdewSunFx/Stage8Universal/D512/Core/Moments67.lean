import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 406
theorem moment406_fast : wMomentFast 512 1344 3328 64 406 gramLines = moment406 := by decide +kernel
momentDef 407
theorem moment407_fast : wMomentFast 512 1344 3328 64 407 gramLines = moment407 := by decide +kernel
noncomputable def momentsBlock67 : List Int := [moment406, moment407]
theorem momentsBlock67_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (406+i) gramLines) = momentsBlock67 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock67, moment406_fast, moment407_fast]
end Stage8Universal.D512
