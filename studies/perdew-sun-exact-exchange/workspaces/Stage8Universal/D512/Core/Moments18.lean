import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 208
theorem moment208_fast : wMomentFast 512 1344 3328 64 208 gramLines = moment208 := by decide +kernel
momentDef 209
theorem moment209_fast : wMomentFast 512 1344 3328 64 209 gramLines = moment209 := by decide +kernel
momentDef 210
theorem moment210_fast : wMomentFast 512 1344 3328 64 210 gramLines = moment210 := by decide +kernel
momentDef 211
theorem moment211_fast : wMomentFast 512 1344 3328 64 211 gramLines = moment211 := by decide +kernel
momentDef 212
theorem moment212_fast : wMomentFast 512 1344 3328 64 212 gramLines = moment212 := by decide +kernel
momentDef 213
theorem moment213_fast : wMomentFast 512 1344 3328 64 213 gramLines = moment213 := by decide +kernel
momentDef 214
theorem moment214_fast : wMomentFast 512 1344 3328 64 214 gramLines = moment214 := by decide +kernel
momentDef 215
theorem moment215_fast : wMomentFast 512 1344 3328 64 215 gramLines = moment215 := by decide +kernel
noncomputable def momentsBlock18 : List Int := [moment208, moment209, moment210, moment211, moment212, moment213, moment214, moment215]
theorem momentsBlock18_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (208+i) gramLines) = momentsBlock18 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock18, moment208_fast, moment209_fast, moment210_fast, moment211_fast, moment212_fast, moment213_fast, moment214_fast, moment215_fast]
end Stage8Universal.D512
