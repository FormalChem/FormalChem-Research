import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 304
theorem moment304_fast : wMomentFast 512 1344 3328 64 304 gramLines = moment304 := by decide +kernel
momentDef 305
theorem moment305_fast : wMomentFast 512 1344 3328 64 305 gramLines = moment305 := by decide +kernel
momentDef 306
theorem moment306_fast : wMomentFast 512 1344 3328 64 306 gramLines = moment306 := by decide +kernel
momentDef 307
theorem moment307_fast : wMomentFast 512 1344 3328 64 307 gramLines = moment307 := by decide +kernel
noncomputable def momentsBlock36 : List Int := [moment304, moment305, moment306, moment307]
theorem momentsBlock36_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (304+i) gramLines) = momentsBlock36 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock36, moment304_fast, moment305_fast, moment306_fast, moment307_fast]
end Stage8Universal.D512
