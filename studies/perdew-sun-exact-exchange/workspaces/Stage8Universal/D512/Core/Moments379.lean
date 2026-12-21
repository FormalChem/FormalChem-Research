import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 901
theorem moment901_fast : wMomentFast 512 1344 3328 64 901 gramLines = moment901 := by decide +kernel
momentDef 902
theorem moment902_fast : wMomentFast 512 1344 3328 64 902 gramLines = moment902 := by decide +kernel
noncomputable def momentsBlock379 : List Int := [moment901, moment902]
theorem momentsBlock379_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (901+i) gramLines) = momentsBlock379 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock379, moment901_fast, moment902_fast]
end Stage8Universal.D512
