import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 496
theorem moment496_fast : wMomentFast 512 1344 3328 64 496 gramLines = moment496 := by decide +kernel
momentDef 497
theorem moment497_fast : wMomentFast 512 1344 3328 64 497 gramLines = moment497 := by decide +kernel
noncomputable def momentsBlock112 : List Int := [moment496, moment497]
theorem momentsBlock112_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (496+i) gramLines) = momentsBlock112 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock112, moment496_fast, moment497_fast]
end Stage8Universal.D512
