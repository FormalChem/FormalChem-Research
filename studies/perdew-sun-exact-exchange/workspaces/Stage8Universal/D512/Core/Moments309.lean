import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 761
theorem moment761_fast : wMomentFast 512 1344 3328 64 761 gramLines = moment761 := by decide +kernel
momentDef 762
theorem moment762_fast : wMomentFast 512 1344 3328 64 762 gramLines = moment762 := by decide +kernel
noncomputable def momentsBlock309 : List Int := [moment761, moment762]
theorem momentsBlock309_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (761+i) gramLines) = momentsBlock309 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock309, moment761_fast, moment762_fast]
end Stage8Universal.D512
