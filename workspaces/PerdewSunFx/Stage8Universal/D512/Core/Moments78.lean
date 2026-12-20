import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 428
theorem moment428_fast : wMomentFast 512 1344 3328 64 428 gramLines = moment428 := by decide +kernel
momentDef 429
theorem moment429_fast : wMomentFast 512 1344 3328 64 429 gramLines = moment429 := by decide +kernel
noncomputable def momentsBlock78 : List Int := [moment428, moment429]
theorem momentsBlock78_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (428+i) gramLines) = momentsBlock78 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock78, moment428_fast, moment429_fast]
end Stage8Universal.D512
