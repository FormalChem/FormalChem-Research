import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 430
theorem moment430_fast : wMomentFast 512 1344 3328 64 430 gramLines = moment430 := by decide +kernel
momentDef 431
theorem moment431_fast : wMomentFast 512 1344 3328 64 431 gramLines = moment431 := by decide +kernel
noncomputable def momentsBlock79 : List Int := [moment430, moment431]
theorem momentsBlock79_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (430+i) gramLines) = momentsBlock79 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock79, moment430_fast, moment431_fast]
end Stage8Universal.D512
