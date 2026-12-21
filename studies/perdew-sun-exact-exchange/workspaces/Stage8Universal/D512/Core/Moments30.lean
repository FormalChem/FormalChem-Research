import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 280
theorem moment280_fast : wMomentFast 512 1344 3328 64 280 gramLines = moment280 := by decide +kernel
momentDef 281
theorem moment281_fast : wMomentFast 512 1344 3328 64 281 gramLines = moment281 := by decide +kernel
momentDef 282
theorem moment282_fast : wMomentFast 512 1344 3328 64 282 gramLines = moment282 := by decide +kernel
momentDef 283
theorem moment283_fast : wMomentFast 512 1344 3328 64 283 gramLines = moment283 := by decide +kernel
noncomputable def momentsBlock30 : List Int := [moment280, moment281, moment282, moment283]
theorem momentsBlock30_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (280+i) gramLines) = momentsBlock30 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock30, moment280_fast, moment281_fast, moment282_fast, moment283_fast]
end Stage8Universal.D512
