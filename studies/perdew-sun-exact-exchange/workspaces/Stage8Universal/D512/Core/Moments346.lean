import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 835
theorem moment835_fast : wMomentFast 512 1344 3328 64 835 gramLines = moment835 := by decide +kernel
momentDef 836
theorem moment836_fast : wMomentFast 512 1344 3328 64 836 gramLines = moment836 := by decide +kernel
noncomputable def momentsBlock346 : List Int := [moment835, moment836]
theorem momentsBlock346_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (835+i) gramLines) = momentsBlock346 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock346, moment835_fast, moment836_fast]
end Stage8Universal.D512
