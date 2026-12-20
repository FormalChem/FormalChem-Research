import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 921
theorem moment921_fast : wMomentFast 512 1344 3328 64 921 gramLines = moment921 := by decide +kernel
momentDef 922
theorem moment922_fast : wMomentFast 512 1344 3328 64 922 gramLines = moment922 := by decide +kernel
noncomputable def momentsBlock389 : List Int := [moment921, moment922]
theorem momentsBlock389_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (921+i) gramLines) = momentsBlock389 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock389, moment921_fast, moment922_fast]
end Stage8Universal.D512
