import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 911
theorem moment911_fast : wMomentFast 512 1344 3328 64 911 gramLines = moment911 := by decide +kernel
momentDef 912
theorem moment912_fast : wMomentFast 512 1344 3328 64 912 gramLines = moment912 := by decide +kernel
noncomputable def momentsBlock384 : List Int := [moment911, moment912]
theorem momentsBlock384_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (911+i) gramLines) = momentsBlock384 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock384, moment911_fast, moment912_fast]
end Stage8Universal.D512
