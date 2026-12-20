import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 903
theorem moment903_fast : wMomentFast 512 1344 3328 64 903 gramLines = moment903 := by decide +kernel
momentDef 904
theorem moment904_fast : wMomentFast 512 1344 3328 64 904 gramLines = moment904 := by decide +kernel
noncomputable def momentsBlock380 : List Int := [moment903, moment904]
theorem momentsBlock380_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (903+i) gramLines) = momentsBlock380 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock380, moment903_fast, moment904_fast]
end Stage8Universal.D512
