import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 659
theorem moment659_fast : wMomentFast 512 1344 3328 64 659 gramLines = moment659 := by decide +kernel
noncomputable def momentsBlock235 : List Int := [moment659]
theorem momentsBlock235_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (659+i) gramLines) = momentsBlock235 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock235, moment659_fast]
end Stage8Universal.D512
