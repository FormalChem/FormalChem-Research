import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 645
theorem moment645_fast : wMomentFast 512 1344 3328 64 645 gramLines = moment645 := by decide +kernel
noncomputable def momentsBlock221 : List Int := [moment645]
theorem momentsBlock221_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (645+i) gramLines) = momentsBlock221 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock221, moment645_fast]
end Stage8Universal.D512
