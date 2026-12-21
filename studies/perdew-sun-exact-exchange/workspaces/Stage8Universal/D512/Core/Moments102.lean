import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 476
theorem moment476_fast : wMomentFast 512 1344 3328 64 476 gramLines = moment476 := by decide +kernel
momentDef 477
theorem moment477_fast : wMomentFast 512 1344 3328 64 477 gramLines = moment477 := by decide +kernel
noncomputable def momentsBlock102 : List Int := [moment476, moment477]
theorem momentsBlock102_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (476+i) gramLines) = momentsBlock102 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock102, moment476_fast, moment477_fast]
end Stage8Universal.D512
