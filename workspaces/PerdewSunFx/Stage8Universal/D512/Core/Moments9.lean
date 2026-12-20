import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 136
theorem moment136_fast : wMomentFast 512 1344 3328 64 136 gramLines = moment136 := by decide +kernel
momentDef 137
theorem moment137_fast : wMomentFast 512 1344 3328 64 137 gramLines = moment137 := by decide +kernel
momentDef 138
theorem moment138_fast : wMomentFast 512 1344 3328 64 138 gramLines = moment138 := by decide +kernel
momentDef 139
theorem moment139_fast : wMomentFast 512 1344 3328 64 139 gramLines = moment139 := by decide +kernel
momentDef 140
theorem moment140_fast : wMomentFast 512 1344 3328 64 140 gramLines = moment140 := by decide +kernel
momentDef 141
theorem moment141_fast : wMomentFast 512 1344 3328 64 141 gramLines = moment141 := by decide +kernel
momentDef 142
theorem moment142_fast : wMomentFast 512 1344 3328 64 142 gramLines = moment142 := by decide +kernel
momentDef 143
theorem moment143_fast : wMomentFast 512 1344 3328 64 143 gramLines = moment143 := by decide +kernel
noncomputable def momentsBlock9 : List Int := [moment136, moment137, moment138, moment139, moment140, moment141, moment142, moment143]
theorem momentsBlock9_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (136+i) gramLines) = momentsBlock9 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock9, moment136_fast, moment137_fast, moment138_fast, moment139_fast, moment140_fast, moment141_fast, moment142_fast, moment143_fast]
end Stage8Universal.D512
