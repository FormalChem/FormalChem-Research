import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 564
theorem moment564_fast : wMomentFast 512 1344 3328 64 564 gramLines = moment564 := by decide +kernel
momentDef 565
theorem moment565_fast : wMomentFast 512 1344 3328 64 565 gramLines = moment565 := by decide +kernel
noncomputable def momentsBlock146 : List Int := [moment564, moment565]
theorem momentsBlock146_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (564+i) gramLines) = momentsBlock146 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock146, moment564_fast, moment565_fast]
end Stage8Universal.D512
