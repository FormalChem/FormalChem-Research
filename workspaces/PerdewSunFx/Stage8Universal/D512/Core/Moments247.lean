import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 671
theorem moment671_fast : wMomentFast 512 1344 3328 64 671 gramLines = moment671 := by decide +kernel
noncomputable def momentsBlock247 : List Int := [moment671]
theorem momentsBlock247_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (671+i) gramLines) = momentsBlock247 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock247, moment671_fast]
end Stage8Universal.D512
