import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 438
theorem moment438_fast : wMomentFast 512 1344 3328 64 438 gramLines = moment438 := by decide +kernel
momentDef 439
theorem moment439_fast : wMomentFast 512 1344 3328 64 439 gramLines = moment439 := by decide +kernel
noncomputable def momentsBlock83 : List Int := [moment438, moment439]
theorem momentsBlock83_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (438+i) gramLines) = momentsBlock83 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock83, moment438_fast, moment439_fast]
end Stage8Universal.D512
