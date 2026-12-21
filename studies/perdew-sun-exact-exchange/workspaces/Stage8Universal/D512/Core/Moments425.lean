import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 993
theorem moment993_fast : wMomentFast 512 1344 3328 64 993 gramLines = moment993 := by decide +kernel
momentDef 994
theorem moment994_fast : wMomentFast 512 1344 3328 64 994 gramLines = moment994 := by decide +kernel
noncomputable def momentsBlock425 : List Int := [moment993, moment994]
theorem momentsBlock425_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (993+i) gramLines) = momentsBlock425 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock425, moment993_fast, moment994_fast]
end Stage8Universal.D512
