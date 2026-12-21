import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 593
theorem moment593_fast : wMomentFast 512 1344 3328 64 593 gramLines = moment593 := by decide +kernel
noncomputable def momentsBlock169 : List Int := [moment593]
theorem momentsBlock169_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (593+i) gramLines) = momentsBlock169 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock169, moment593_fast]
end Stage8Universal.D512
