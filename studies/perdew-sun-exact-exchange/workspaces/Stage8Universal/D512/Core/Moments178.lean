import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 602
theorem moment602_fast : wMomentFast 512 1344 3328 64 602 gramLines = moment602 := by decide +kernel
noncomputable def momentsBlock178 : List Int := [moment602]
theorem momentsBlock178_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (602+i) gramLines) = momentsBlock178 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock178, moment602_fast]
end Stage8Universal.D512
