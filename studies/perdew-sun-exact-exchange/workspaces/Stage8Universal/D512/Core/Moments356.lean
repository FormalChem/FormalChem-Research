import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 855
theorem moment855_fast : wMomentFast 512 1344 3328 64 855 gramLines = moment855 := by decide +kernel
momentDef 856
theorem moment856_fast : wMomentFast 512 1344 3328 64 856 gramLines = moment856 := by decide +kernel
noncomputable def momentsBlock356 : List Int := [moment855, moment856]
theorem momentsBlock356_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (855+i) gramLines) = momentsBlock356 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock356, moment855_fast, moment856_fast]
end Stage8Universal.D512
