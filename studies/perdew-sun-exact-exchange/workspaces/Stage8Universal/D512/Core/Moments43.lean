import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 332
theorem moment332_fast : wMomentFast 512 1344 3328 64 332 gramLines = moment332 := by decide +kernel
momentDef 333
theorem moment333_fast : wMomentFast 512 1344 3328 64 333 gramLines = moment333 := by decide +kernel
momentDef 334
theorem moment334_fast : wMomentFast 512 1344 3328 64 334 gramLines = moment334 := by decide +kernel
momentDef 335
theorem moment335_fast : wMomentFast 512 1344 3328 64 335 gramLines = moment335 := by decide +kernel
noncomputable def momentsBlock43 : List Int := [moment332, moment333, moment334, moment335]
theorem momentsBlock43_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (332+i) gramLines) = momentsBlock43 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock43, moment332_fast, moment333_fast, moment334_fast, moment335_fast]
end Stage8Universal.D512
