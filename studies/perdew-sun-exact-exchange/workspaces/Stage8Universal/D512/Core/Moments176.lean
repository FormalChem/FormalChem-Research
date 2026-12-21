import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 600
theorem moment600_fast : wMomentFast 512 1344 3328 64 600 gramLines = moment600 := by decide +kernel
noncomputable def momentsBlock176 : List Int := [moment600]
theorem momentsBlock176_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (600+i) gramLines) = momentsBlock176 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock176, moment600_fast]
end Stage8Universal.D512
