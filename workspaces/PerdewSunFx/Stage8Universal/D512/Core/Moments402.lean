import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 947
theorem moment947_fast : wMomentFast 512 1344 3328 64 947 gramLines = moment947 := by decide +kernel
momentDef 948
theorem moment948_fast : wMomentFast 512 1344 3328 64 948 gramLines = moment948 := by decide +kernel
noncomputable def momentsBlock402 : List Int := [moment947, moment948]
theorem momentsBlock402_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (947+i) gramLines) = momentsBlock402 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock402, moment947_fast, moment948_fast]
end Stage8Universal.D512
