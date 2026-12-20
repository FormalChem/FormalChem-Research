import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 248
theorem moment248_fast : wMomentFast 512 1344 3328 64 248 gramLines = moment248 := by decide +kernel
momentDef 249
theorem moment249_fast : wMomentFast 512 1344 3328 64 249 gramLines = moment249 := by decide +kernel
momentDef 250
theorem moment250_fast : wMomentFast 512 1344 3328 64 250 gramLines = moment250 := by decide +kernel
momentDef 251
theorem moment251_fast : wMomentFast 512 1344 3328 64 251 gramLines = moment251 := by decide +kernel
momentDef 252
theorem moment252_fast : wMomentFast 512 1344 3328 64 252 gramLines = moment252 := by decide +kernel
momentDef 253
theorem moment253_fast : wMomentFast 512 1344 3328 64 253 gramLines = moment253 := by decide +kernel
momentDef 254
theorem moment254_fast : wMomentFast 512 1344 3328 64 254 gramLines = moment254 := by decide +kernel
momentDef 255
theorem moment255_fast : wMomentFast 512 1344 3328 64 255 gramLines = moment255 := by decide +kernel
noncomputable def momentsBlock23 : List Int := [moment248, moment249, moment250, moment251, moment252, moment253, moment254, moment255]
theorem momentsBlock23_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (248+i) gramLines) = momentsBlock23 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock23, moment248_fast, moment249_fast, moment250_fast, moment251_fast, moment252_fast, moment253_fast, moment254_fast, moment255_fast]
end Stage8Universal.D512
