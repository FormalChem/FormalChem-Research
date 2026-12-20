import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 486
theorem moment486_fast : wMomentFast 512 1344 3328 64 486 gramLines = moment486 := by decide +kernel
momentDef 487
theorem moment487_fast : wMomentFast 512 1344 3328 64 487 gramLines = moment487 := by decide +kernel
noncomputable def momentsBlock107 : List Int := [moment486, moment487]
theorem momentsBlock107_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (486+i) gramLines) = momentsBlock107 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock107, moment486_fast, moment487_fast]
end Stage8Universal.D512
