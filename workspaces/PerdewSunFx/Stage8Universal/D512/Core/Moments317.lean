import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 777
theorem moment777_fast : wMomentFast 512 1344 3328 64 777 gramLines = moment777 := by decide +kernel
momentDef 778
theorem moment778_fast : wMomentFast 512 1344 3328 64 778 gramLines = moment778 := by decide +kernel
noncomputable def momentsBlock317 : List Int := [moment777, moment778]
theorem momentsBlock317_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (777+i) gramLines) = momentsBlock317 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock317, moment777_fast, moment778_fast]
end Stage8Universal.D512
