import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 853
theorem moment853_fast : wMomentFast 512 1344 3328 64 853 gramLines = moment853 := by decide +kernel
momentDef 854
theorem moment854_fast : wMomentFast 512 1344 3328 64 854 gramLines = moment854 := by decide +kernel
noncomputable def momentsBlock355 : List Int := [moment853, moment854]
theorem momentsBlock355_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (853+i) gramLines) = momentsBlock355 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock355, moment853_fast, moment854_fast]
end Stage8Universal.D512
