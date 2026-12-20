import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 737
theorem moment737_fast : wMomentFast 512 1344 3328 64 737 gramLines = moment737 := by decide +kernel
momentDef 738
theorem moment738_fast : wMomentFast 512 1344 3328 64 738 gramLines = moment738 := by decide +kernel
noncomputable def momentsBlock297 : List Int := [moment737, moment738]
theorem momentsBlock297_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (737+i) gramLines) = momentsBlock297 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock297, moment737_fast, moment738_fast]
end Stage8Universal.D512
