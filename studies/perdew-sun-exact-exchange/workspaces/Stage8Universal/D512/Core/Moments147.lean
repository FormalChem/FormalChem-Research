import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 566
theorem moment566_fast : wMomentFast 512 1344 3328 64 566 gramLines = moment566 := by decide +kernel
momentDef 567
theorem moment567_fast : wMomentFast 512 1344 3328 64 567 gramLines = moment567 := by decide +kernel
noncomputable def momentsBlock147 : List Int := [moment566, moment567]
theorem momentsBlock147_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (566+i) gramLines) = momentsBlock147 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock147, moment566_fast, moment567_fast]
end Stage8Universal.D512
