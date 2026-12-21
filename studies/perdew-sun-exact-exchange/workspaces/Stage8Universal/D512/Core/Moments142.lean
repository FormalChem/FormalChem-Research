import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 556
theorem moment556_fast : wMomentFast 512 1344 3328 64 556 gramLines = moment556 := by decide +kernel
momentDef 557
theorem moment557_fast : wMomentFast 512 1344 3328 64 557 gramLines = moment557 := by decide +kernel
noncomputable def momentsBlock142 : List Int := [moment556, moment557]
theorem momentsBlock142_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (556+i) gramLines) = momentsBlock142 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock142, moment556_fast, moment557_fast]
end Stage8Universal.D512
