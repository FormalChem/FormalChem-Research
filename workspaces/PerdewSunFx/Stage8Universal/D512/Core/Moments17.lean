import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 200
theorem moment200_fast : wMomentFast 512 1344 3328 64 200 gramLines = moment200 := by decide +kernel
momentDef 201
theorem moment201_fast : wMomentFast 512 1344 3328 64 201 gramLines = moment201 := by decide +kernel
momentDef 202
theorem moment202_fast : wMomentFast 512 1344 3328 64 202 gramLines = moment202 := by decide +kernel
momentDef 203
theorem moment203_fast : wMomentFast 512 1344 3328 64 203 gramLines = moment203 := by decide +kernel
momentDef 204
theorem moment204_fast : wMomentFast 512 1344 3328 64 204 gramLines = moment204 := by decide +kernel
momentDef 205
theorem moment205_fast : wMomentFast 512 1344 3328 64 205 gramLines = moment205 := by decide +kernel
momentDef 206
theorem moment206_fast : wMomentFast 512 1344 3328 64 206 gramLines = moment206 := by decide +kernel
momentDef 207
theorem moment207_fast : wMomentFast 512 1344 3328 64 207 gramLines = moment207 := by decide +kernel
noncomputable def momentsBlock17 : List Int := [moment200, moment201, moment202, moment203, moment204, moment205, moment206, moment207]
theorem momentsBlock17_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (200+i) gramLines) = momentsBlock17 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock17, moment200_fast, moment201_fast, moment202_fast, moment203_fast, moment204_fast, moment205_fast, moment206_fast, moment207_fast]
end Stage8Universal.D512
