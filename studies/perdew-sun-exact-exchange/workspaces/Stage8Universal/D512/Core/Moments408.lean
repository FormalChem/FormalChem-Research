import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 959
theorem moment959_fast : wMomentFast 512 1344 3328 64 959 gramLines = moment959 := by decide +kernel
momentDef 960
theorem moment960_fast : wMomentFast 512 1344 3328 64 960 gramLines = moment960 := by decide +kernel
noncomputable def momentsBlock408 : List Int := [moment959, moment960]
theorem momentsBlock408_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (959+i) gramLines) = momentsBlock408 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock408, moment959_fast, moment960_fast]
end Stage8Universal.D512
