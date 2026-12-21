import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 709
theorem moment709_fast : wMomentFast 512 1344 3328 64 709 gramLines = moment709 := by decide +kernel
momentDef 710
theorem moment710_fast : wMomentFast 512 1344 3328 64 710 gramLines = moment710 := by decide +kernel
noncomputable def momentsBlock283 : List Int := [moment709, moment710]
theorem momentsBlock283_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (709+i) gramLines) = momentsBlock283 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock283, moment709_fast, moment710_fast]
end Stage8Universal.D512
