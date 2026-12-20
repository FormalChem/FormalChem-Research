import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 224
theorem moment224_fast : wMomentFast 512 1344 3328 64 224 gramLines = moment224 := by decide +kernel
momentDef 225
theorem moment225_fast : wMomentFast 512 1344 3328 64 225 gramLines = moment225 := by decide +kernel
momentDef 226
theorem moment226_fast : wMomentFast 512 1344 3328 64 226 gramLines = moment226 := by decide +kernel
momentDef 227
theorem moment227_fast : wMomentFast 512 1344 3328 64 227 gramLines = moment227 := by decide +kernel
momentDef 228
theorem moment228_fast : wMomentFast 512 1344 3328 64 228 gramLines = moment228 := by decide +kernel
momentDef 229
theorem moment229_fast : wMomentFast 512 1344 3328 64 229 gramLines = moment229 := by decide +kernel
momentDef 230
theorem moment230_fast : wMomentFast 512 1344 3328 64 230 gramLines = moment230 := by decide +kernel
momentDef 231
theorem moment231_fast : wMomentFast 512 1344 3328 64 231 gramLines = moment231 := by decide +kernel
noncomputable def momentsBlock20 : List Int := [moment224, moment225, moment226, moment227, moment228, moment229, moment230, moment231]
theorem momentsBlock20_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (224+i) gramLines) = momentsBlock20 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock20, moment224_fast, moment225_fast, moment226_fast, moment227_fast, moment228_fast, moment229_fast, moment230_fast, moment231_fast]
end Stage8Universal.D512
