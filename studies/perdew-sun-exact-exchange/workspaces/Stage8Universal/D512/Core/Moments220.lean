import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 644
theorem moment644_fast : wMomentFast 512 1344 3328 64 644 gramLines = moment644 := by decide +kernel
noncomputable def momentsBlock220 : List Int := [moment644]
theorem momentsBlock220_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (644+i) gramLines) = momentsBlock220 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock220, moment644_fast]
end Stage8Universal.D512
