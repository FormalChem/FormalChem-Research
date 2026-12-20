import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 941
theorem moment941_fast : wMomentFast 512 1344 3328 64 941 gramLines = moment941 := by decide +kernel
momentDef 942
theorem moment942_fast : wMomentFast 512 1344 3328 64 942 gramLines = moment942 := by decide +kernel
noncomputable def momentsBlock399 : List Int := [moment941, moment942]
theorem momentsBlock399_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (941+i) gramLines) = momentsBlock399 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock399, moment941_fast, moment942_fast]
end Stage8Universal.D512
