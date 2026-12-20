import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 686
theorem moment686_fast : wMomentFast 512 1344 3328 64 686 gramLines = moment686 := by decide +kernel
noncomputable def momentsBlock262 : List Int := [moment686]
theorem momentsBlock262_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (686+i) gramLines) = momentsBlock262 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock262, moment686_fast]
end Stage8Universal.D512
