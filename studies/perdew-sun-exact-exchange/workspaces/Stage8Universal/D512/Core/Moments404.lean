import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 951
theorem moment951_fast : wMomentFast 512 1344 3328 64 951 gramLines = moment951 := by decide +kernel
momentDef 952
theorem moment952_fast : wMomentFast 512 1344 3328 64 952 gramLines = moment952 := by decide +kernel
noncomputable def momentsBlock404 : List Int := [moment951, moment952]
theorem momentsBlock404_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (951+i) gramLines) = momentsBlock404 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock404, moment951_fast, moment952_fast]
end Stage8Universal.D512
