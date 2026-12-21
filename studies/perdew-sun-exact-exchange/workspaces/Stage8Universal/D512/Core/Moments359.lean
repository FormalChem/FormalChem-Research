import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 861
theorem moment861_fast : wMomentFast 512 1344 3328 64 861 gramLines = moment861 := by decide +kernel
momentDef 862
theorem moment862_fast : wMomentFast 512 1344 3328 64 862 gramLines = moment862 := by decide +kernel
noncomputable def momentsBlock359 : List Int := [moment861, moment862]
theorem momentsBlock359_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (861+i) gramLines) = momentsBlock359 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock359, moment861_fast, moment862_fast]
end Stage8Universal.D512
