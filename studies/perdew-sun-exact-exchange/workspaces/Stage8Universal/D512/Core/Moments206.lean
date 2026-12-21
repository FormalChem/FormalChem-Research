import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 630
theorem moment630_fast : wMomentFast 512 1344 3328 64 630 gramLines = moment630 := by decide +kernel
noncomputable def momentsBlock206 : List Int := [moment630]
theorem momentsBlock206_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (630+i) gramLines) = momentsBlock206 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock206, moment630_fast]
end Stage8Universal.D512
