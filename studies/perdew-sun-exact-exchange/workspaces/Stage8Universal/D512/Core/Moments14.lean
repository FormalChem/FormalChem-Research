import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 176
theorem moment176_fast : wMomentFast 512 1344 3328 64 176 gramLines = moment176 := by decide +kernel
momentDef 177
theorem moment177_fast : wMomentFast 512 1344 3328 64 177 gramLines = moment177 := by decide +kernel
momentDef 178
theorem moment178_fast : wMomentFast 512 1344 3328 64 178 gramLines = moment178 := by decide +kernel
momentDef 179
theorem moment179_fast : wMomentFast 512 1344 3328 64 179 gramLines = moment179 := by decide +kernel
momentDef 180
theorem moment180_fast : wMomentFast 512 1344 3328 64 180 gramLines = moment180 := by decide +kernel
momentDef 181
theorem moment181_fast : wMomentFast 512 1344 3328 64 181 gramLines = moment181 := by decide +kernel
momentDef 182
theorem moment182_fast : wMomentFast 512 1344 3328 64 182 gramLines = moment182 := by decide +kernel
momentDef 183
theorem moment183_fast : wMomentFast 512 1344 3328 64 183 gramLines = moment183 := by decide +kernel
noncomputable def momentsBlock14 : List Int := [moment176, moment177, moment178, moment179, moment180, moment181, moment182, moment183]
theorem momentsBlock14_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (176+i) gramLines) = momentsBlock14 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock14, moment176_fast, moment177_fast, moment178_fast, moment179_fast, moment180_fast, moment181_fast, moment182_fast, moment183_fast]
end Stage8Universal.D512
