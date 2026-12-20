import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 895
theorem moment895_fast : wMomentFast 512 1344 3328 64 895 gramLines = moment895 := by decide +kernel
momentDef 896
theorem moment896_fast : wMomentFast 512 1344 3328 64 896 gramLines = moment896 := by decide +kernel
noncomputable def momentsBlock376 : List Int := [moment895, moment896]
theorem momentsBlock376_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (895+i) gramLines) = momentsBlock376 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock376, moment895_fast, moment896_fast]
end Stage8Universal.D512
