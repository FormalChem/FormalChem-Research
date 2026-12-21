import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 328
theorem moment328_fast : wMomentFast 512 1344 3328 64 328 gramLines = moment328 := by decide +kernel
momentDef 329
theorem moment329_fast : wMomentFast 512 1344 3328 64 329 gramLines = moment329 := by decide +kernel
momentDef 330
theorem moment330_fast : wMomentFast 512 1344 3328 64 330 gramLines = moment330 := by decide +kernel
momentDef 331
theorem moment331_fast : wMomentFast 512 1344 3328 64 331 gramLines = moment331 := by decide +kernel
noncomputable def momentsBlock42 : List Int := [moment328, moment329, moment330, moment331]
theorem momentsBlock42_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (328+i) gramLines) = momentsBlock42 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock42, moment328_fast, moment329_fast, moment330_fast, moment331_fast]
end Stage8Universal.D512
