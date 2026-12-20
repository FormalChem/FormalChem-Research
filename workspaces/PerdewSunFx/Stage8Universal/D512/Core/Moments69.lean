import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 410
theorem moment410_fast : wMomentFast 512 1344 3328 64 410 gramLines = moment410 := by decide +kernel
momentDef 411
theorem moment411_fast : wMomentFast 512 1344 3328 64 411 gramLines = moment411 := by decide +kernel
noncomputable def momentsBlock69 : List Int := [moment410, moment411]
theorem momentsBlock69_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (410+i) gramLines) = momentsBlock69 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock69, moment410_fast, moment411_fast]
end Stage8Universal.D512
