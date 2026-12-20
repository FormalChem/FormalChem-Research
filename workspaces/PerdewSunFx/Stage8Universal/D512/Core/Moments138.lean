import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 548
theorem moment548_fast : wMomentFast 512 1344 3328 64 548 gramLines = moment548 := by decide +kernel
momentDef 549
theorem moment549_fast : wMomentFast 512 1344 3328 64 549 gramLines = moment549 := by decide +kernel
noncomputable def momentsBlock138 : List Int := [moment548, moment549]
theorem momentsBlock138_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (548+i) gramLines) = momentsBlock138 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock138, moment548_fast, moment549_fast]
end Stage8Universal.D512
