import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 484
theorem moment484_fast : wMomentFast 512 1344 3328 64 484 gramLines = moment484 := by decide +kernel
momentDef 485
theorem moment485_fast : wMomentFast 512 1344 3328 64 485 gramLines = moment485 := by decide +kernel
noncomputable def momentsBlock106 : List Int := [moment484, moment485]
theorem momentsBlock106_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (484+i) gramLines) = momentsBlock106 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock106, moment484_fast, moment485_fast]
end Stage8Universal.D512
