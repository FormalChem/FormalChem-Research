import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 160
theorem moment160_fast : wMomentFast 512 1344 3328 64 160 gramLines = moment160 := by decide +kernel
momentDef 161
theorem moment161_fast : wMomentFast 512 1344 3328 64 161 gramLines = moment161 := by decide +kernel
momentDef 162
theorem moment162_fast : wMomentFast 512 1344 3328 64 162 gramLines = moment162 := by decide +kernel
momentDef 163
theorem moment163_fast : wMomentFast 512 1344 3328 64 163 gramLines = moment163 := by decide +kernel
momentDef 164
theorem moment164_fast : wMomentFast 512 1344 3328 64 164 gramLines = moment164 := by decide +kernel
momentDef 165
theorem moment165_fast : wMomentFast 512 1344 3328 64 165 gramLines = moment165 := by decide +kernel
momentDef 166
theorem moment166_fast : wMomentFast 512 1344 3328 64 166 gramLines = moment166 := by decide +kernel
momentDef 167
theorem moment167_fast : wMomentFast 512 1344 3328 64 167 gramLines = moment167 := by decide +kernel
noncomputable def momentsBlock12 : List Int := [moment160, moment161, moment162, moment163, moment164, moment165, moment166, moment167]
theorem momentsBlock12_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (160+i) gramLines) = momentsBlock12 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock12, moment160_fast, moment161_fast, moment162_fast, moment163_fast, moment164_fast, moment165_fast, moment166_fast, moment167_fast]
end Stage8Universal.D512
