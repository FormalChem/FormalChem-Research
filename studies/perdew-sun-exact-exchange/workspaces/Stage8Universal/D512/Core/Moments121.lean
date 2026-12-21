import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 514
theorem moment514_fast : wMomentFast 512 1344 3328 64 514 gramLines = moment514 := by decide +kernel
momentDef 515
theorem moment515_fast : wMomentFast 512 1344 3328 64 515 gramLines = moment515 := by decide +kernel
noncomputable def momentsBlock121 : List Int := [moment514, moment515]
theorem momentsBlock121_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (514+i) gramLines) = momentsBlock121 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock121, moment514_fast, moment515_fast]
end Stage8Universal.D512
