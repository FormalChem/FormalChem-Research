import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 807
theorem moment807_fast : wMomentFast 512 1344 3328 64 807 gramLines = moment807 := by decide +kernel
momentDef 808
theorem moment808_fast : wMomentFast 512 1344 3328 64 808 gramLines = moment808 := by decide +kernel
noncomputable def momentsBlock332 : List Int := [moment807, moment808]
theorem momentsBlock332_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (807+i) gramLines) = momentsBlock332 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock332, moment807_fast, moment808_fast]
end Stage8Universal.D512
