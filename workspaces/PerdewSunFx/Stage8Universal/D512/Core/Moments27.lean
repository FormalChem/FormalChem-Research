import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 268
theorem moment268_fast : wMomentFast 512 1344 3328 64 268 gramLines = moment268 := by decide +kernel
momentDef 269
theorem moment269_fast : wMomentFast 512 1344 3328 64 269 gramLines = moment269 := by decide +kernel
momentDef 270
theorem moment270_fast : wMomentFast 512 1344 3328 64 270 gramLines = moment270 := by decide +kernel
momentDef 271
theorem moment271_fast : wMomentFast 512 1344 3328 64 271 gramLines = moment271 := by decide +kernel
noncomputable def momentsBlock27 : List Int := [moment268, moment269, moment270, moment271]
theorem momentsBlock27_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (268+i) gramLines) = momentsBlock27 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock27, moment268_fast, moment269_fast, moment270_fast, moment271_fast]
end Stage8Universal.D512
