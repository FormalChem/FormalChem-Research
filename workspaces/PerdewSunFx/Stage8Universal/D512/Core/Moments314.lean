import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 771
theorem moment771_fast : wMomentFast 512 1344 3328 64 771 gramLines = moment771 := by decide +kernel
momentDef 772
theorem moment772_fast : wMomentFast 512 1344 3328 64 772 gramLines = moment772 := by decide +kernel
noncomputable def momentsBlock314 : List Int := [moment771, moment772]
theorem momentsBlock314_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (771+i) gramLines) = momentsBlock314 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock314, moment771_fast, moment772_fast]
end Stage8Universal.D512
