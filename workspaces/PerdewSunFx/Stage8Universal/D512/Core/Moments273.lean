import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 697
theorem moment697_fast : wMomentFast 512 1344 3328 64 697 gramLines = moment697 := by decide +kernel
noncomputable def momentsBlock273 : List Int := [moment697]
theorem momentsBlock273_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (697+i) gramLines) = momentsBlock273 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock273, moment697_fast]
end Stage8Universal.D512
