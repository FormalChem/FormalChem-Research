import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 570
theorem moment570_fast : wMomentFast 512 1344 3328 64 570 gramLines = moment570 := by decide +kernel
momentDef 571
theorem moment571_fast : wMomentFast 512 1344 3328 64 571 gramLines = moment571 := by decide +kernel
noncomputable def momentsBlock149 : List Int := [moment570, moment571]
theorem momentsBlock149_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (570+i) gramLines) = momentsBlock149 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock149, moment570_fast, moment571_fast]
end Stage8Universal.D512
