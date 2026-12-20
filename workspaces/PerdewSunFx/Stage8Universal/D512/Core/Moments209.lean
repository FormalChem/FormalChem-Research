import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 633
theorem moment633_fast : wMomentFast 512 1344 3328 64 633 gramLines = moment633 := by decide +kernel
noncomputable def momentsBlock209 : List Int := [moment633]
theorem momentsBlock209_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (633+i) gramLines) = momentsBlock209 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock209, moment633_fast]
end Stage8Universal.D512
