import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 805
theorem moment805_fast : wMomentFast 512 1344 3328 64 805 gramLines = moment805 := by decide +kernel
momentDef 806
theorem moment806_fast : wMomentFast 512 1344 3328 64 806 gramLines = moment806 := by decide +kernel
noncomputable def momentsBlock331 : List Int := [moment805, moment806]
theorem momentsBlock331_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (805+i) gramLines) = momentsBlock331 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock331, moment805_fast, moment806_fast]
end Stage8Universal.D512
