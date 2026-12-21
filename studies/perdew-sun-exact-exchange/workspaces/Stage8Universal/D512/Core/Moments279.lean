import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 703
theorem moment703_fast : wMomentFast 512 1344 3328 64 703 gramLines = moment703 := by decide +kernel
noncomputable def momentsBlock279 : List Int := [moment703]
theorem momentsBlock279_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (703+i) gramLines) = momentsBlock279 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock279, moment703_fast]
end Stage8Universal.D512
