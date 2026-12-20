import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 781
theorem moment781_fast : wMomentFast 512 1344 3328 64 781 gramLines = moment781 := by decide +kernel
momentDef 782
theorem moment782_fast : wMomentFast 512 1344 3328 64 782 gramLines = moment782 := by decide +kernel
noncomputable def momentsBlock319 : List Int := [moment781, moment782]
theorem momentsBlock319_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (781+i) gramLines) = momentsBlock319 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock319, moment781_fast, moment782_fast]
end Stage8Universal.D512
