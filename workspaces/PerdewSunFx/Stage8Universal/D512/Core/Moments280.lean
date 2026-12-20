import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 704
theorem moment704_fast : wMomentFast 512 1344 3328 64 704 gramLines = moment704 := by decide +kernel
noncomputable def momentsBlock280 : List Int := [moment704]
theorem momentsBlock280_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (704+i) gramLines) = momentsBlock280 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock280, moment704_fast]
end Stage8Universal.D512
