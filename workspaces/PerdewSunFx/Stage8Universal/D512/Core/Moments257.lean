import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 681
theorem moment681_fast : wMomentFast 512 1344 3328 64 681 gramLines = moment681 := by decide +kernel
noncomputable def momentsBlock257 : List Int := [moment681]
theorem momentsBlock257_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (681+i) gramLines) = momentsBlock257 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock257, moment681_fast]
end Stage8Universal.D512
