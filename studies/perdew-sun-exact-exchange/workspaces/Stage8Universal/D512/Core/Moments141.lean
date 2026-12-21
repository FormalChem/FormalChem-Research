import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 554
theorem moment554_fast : wMomentFast 512 1344 3328 64 554 gramLines = moment554 := by decide +kernel
momentDef 555
theorem moment555_fast : wMomentFast 512 1344 3328 64 555 gramLines = moment555 := by decide +kernel
noncomputable def momentsBlock141 : List Int := [moment554, moment555]
theorem momentsBlock141_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (554+i) gramLines) = momentsBlock141 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock141, moment554_fast, moment555_fast]
end Stage8Universal.D512
