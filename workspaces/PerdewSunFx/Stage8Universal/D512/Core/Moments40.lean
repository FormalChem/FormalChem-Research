import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 320
theorem moment320_fast : wMomentFast 512 1344 3328 64 320 gramLines = moment320 := by decide +kernel
momentDef 321
theorem moment321_fast : wMomentFast 512 1344 3328 64 321 gramLines = moment321 := by decide +kernel
momentDef 322
theorem moment322_fast : wMomentFast 512 1344 3328 64 322 gramLines = moment322 := by decide +kernel
momentDef 323
theorem moment323_fast : wMomentFast 512 1344 3328 64 323 gramLines = moment323 := by decide +kernel
noncomputable def momentsBlock40 : List Int := [moment320, moment321, moment322, moment323]
theorem momentsBlock40_eq_fast : ((List.range 4).map fun i => wMomentFast 512 1344 3328 64 (320+i) gramLines) = momentsBlock40 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock40, moment320_fast, moment321_fast, moment322_fast, moment323_fast]
end Stage8Universal.D512
