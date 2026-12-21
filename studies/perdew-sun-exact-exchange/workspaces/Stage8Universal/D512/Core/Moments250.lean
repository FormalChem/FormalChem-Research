import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 674
theorem moment674_fast : wMomentFast 512 1344 3328 64 674 gramLines = moment674 := by decide +kernel
noncomputable def momentsBlock250 : List Int := [moment674]
theorem momentsBlock250_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (674+i) gramLines) = momentsBlock250 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock250, moment674_fast]
end Stage8Universal.D512
