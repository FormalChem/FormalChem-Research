import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 579
theorem moment579_fast : wMomentFast 512 1344 3328 64 579 gramLines = moment579 := by decide +kernel
noncomputable def momentsBlock155 : List Int := [moment579]
theorem momentsBlock155_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (579+i) gramLines) = momentsBlock155 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock155, moment579_fast]
end Stage8Universal.D512
