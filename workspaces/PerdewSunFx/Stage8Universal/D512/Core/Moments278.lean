import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 702
theorem moment702_fast : wMomentFast 512 1344 3328 64 702 gramLines = moment702 := by decide +kernel
noncomputable def momentsBlock278 : List Int := [moment702]
theorem momentsBlock278_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (702+i) gramLines) = momentsBlock278 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock278, moment702_fast]
end Stage8Universal.D512
