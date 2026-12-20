import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 272
theorem moment272_fast : wMomentFast 512 1344 3328 64 272 gramLines = moment272 := by decide +kernel
momentDef 273
theorem moment273_fast : wMomentFast 512 1344 3328 64 273 gramLines = moment273 := by decide +kernel
momentDef 274
theorem moment274_fast : wMomentFast 512 1344 3328 64 274 gramLines = moment274 := by decide +kernel
momentDef 275
theorem moment275_fast : wMomentFast 512 1344 3328 64 275 gramLines = moment275 := by decide +kernel
noncomputable def momentsBlock28 : List Int := [moment272, moment273, moment274, moment275]
theorem momentsBlock28_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (272+i) gramLines) = momentsBlock28 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock28, moment272_fast, moment273_fast, moment274_fast, moment275_fast]
end Stage8Universal.D512
