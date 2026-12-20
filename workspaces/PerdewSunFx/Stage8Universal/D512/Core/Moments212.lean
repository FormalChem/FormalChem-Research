import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 636
theorem moment636_fast : wMomentFast 512 1344 3328 64 636 gramLines = moment636 := by decide +kernel
noncomputable def momentsBlock212 : List Int := [moment636]
theorem momentsBlock212_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (636+i) gramLines) = momentsBlock212 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock212, moment636_fast]
end Stage8Universal.D512
