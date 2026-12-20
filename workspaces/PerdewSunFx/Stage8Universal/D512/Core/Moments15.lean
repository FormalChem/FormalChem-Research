import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 184
theorem moment184_fast : wMomentFast 512 1344 3328 64 184 gramLines = moment184 := by decide +kernel
momentDef 185
theorem moment185_fast : wMomentFast 512 1344 3328 64 185 gramLines = moment185 := by decide +kernel
momentDef 186
theorem moment186_fast : wMomentFast 512 1344 3328 64 186 gramLines = moment186 := by decide +kernel
momentDef 187
theorem moment187_fast : wMomentFast 512 1344 3328 64 187 gramLines = moment187 := by decide +kernel
momentDef 188
theorem moment188_fast : wMomentFast 512 1344 3328 64 188 gramLines = moment188 := by decide +kernel
momentDef 189
theorem moment189_fast : wMomentFast 512 1344 3328 64 189 gramLines = moment189 := by decide +kernel
momentDef 190
theorem moment190_fast : wMomentFast 512 1344 3328 64 190 gramLines = moment190 := by decide +kernel
momentDef 191
theorem moment191_fast : wMomentFast 512 1344 3328 64 191 gramLines = moment191 := by decide +kernel
noncomputable def momentsBlock15 : List Int := [moment184, moment185, moment186, moment187, moment188, moment189, moment190, moment191]
theorem momentsBlock15_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (184+i) gramLines) = momentsBlock15 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock15, moment184_fast, moment185_fast, moment186_fast, moment187_fast, moment188_fast, moment189_fast, moment190_fast, moment191_fast]
end Stage8Universal.D512
