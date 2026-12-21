import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 580
theorem moment580_fast : wMomentFast 512 1344 3328 64 580 gramLines = moment580 := by decide +kernel
noncomputable def momentsBlock156 : List Int := [moment580]
theorem momentsBlock156_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (580+i) gramLines) = momentsBlock156 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock156, moment580_fast]
end Stage8Universal.D512
