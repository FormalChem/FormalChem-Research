import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 837
theorem moment837_fast : wMomentFast 512 1344 3328 64 837 gramLines = moment837 := by decide +kernel
momentDef 838
theorem moment838_fast : wMomentFast 512 1344 3328 64 838 gramLines = moment838 := by decide +kernel
noncomputable def momentsBlock347 : List Int := [moment837, moment838]
theorem momentsBlock347_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (837+i) gramLines) = momentsBlock347 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock347, moment837_fast, moment838_fast]
end Stage8Universal.D512
