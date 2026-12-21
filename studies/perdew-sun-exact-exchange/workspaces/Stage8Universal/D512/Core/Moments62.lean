import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 396
theorem moment396_fast : wMomentFast 512 1344 3328 64 396 gramLines = moment396 := by decide +kernel
momentDef 397
theorem moment397_fast : wMomentFast 512 1344 3328 64 397 gramLines = moment397 := by decide +kernel
noncomputable def momentsBlock62 : List Int := [moment396, moment397]
theorem momentsBlock62_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (396+i) gramLines) = momentsBlock62 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock62, moment396_fast, moment397_fast]
end Stage8Universal.D512
