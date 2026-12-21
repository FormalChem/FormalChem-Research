import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 592
theorem moment592_fast : wMomentFast 512 1344 3328 64 592 gramLines = moment592 := by decide +kernel
noncomputable def momentsBlock168 : List Int := [moment592]
theorem momentsBlock168_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (592+i) gramLines) = momentsBlock168 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock168, moment592_fast]
end Stage8Universal.D512
