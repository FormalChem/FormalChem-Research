import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 893
theorem moment893_fast : wMomentFast 512 1344 3328 64 893 gramLines = moment893 := by decide +kernel
momentDef 894
theorem moment894_fast : wMomentFast 512 1344 3328 64 894 gramLines = moment894 := by decide +kernel
noncomputable def momentsBlock375 : List Int := [moment893, moment894]
theorem momentsBlock375_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (893+i) gramLines) = momentsBlock375 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock375, moment893_fast, moment894_fast]
end Stage8Universal.D512
