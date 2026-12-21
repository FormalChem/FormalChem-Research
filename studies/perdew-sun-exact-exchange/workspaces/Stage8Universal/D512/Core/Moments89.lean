import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 450
theorem moment450_fast : wMomentFast 512 1344 3328 64 450 gramLines = moment450 := by decide +kernel
momentDef 451
theorem moment451_fast : wMomentFast 512 1344 3328 64 451 gramLines = moment451 := by decide +kernel
noncomputable def momentsBlock89 : List Int := [moment450, moment451]
theorem momentsBlock89_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (450+i) gramLines) = momentsBlock89 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock89, moment450_fast, moment451_fast]
end Stage8Universal.D512
