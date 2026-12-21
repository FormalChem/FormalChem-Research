import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 456
theorem moment456_fast : wMomentFast 512 1344 3328 64 456 gramLines = moment456 := by decide +kernel
momentDef 457
theorem moment457_fast : wMomentFast 512 1344 3328 64 457 gramLines = moment457 := by decide +kernel
noncomputable def momentsBlock92 : List Int := [moment456, moment457]
theorem momentsBlock92_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (456+i) gramLines) = momentsBlock92 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock92, moment456_fast, moment457_fast]
end Stage8Universal.D512
