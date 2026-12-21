import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 631
theorem moment631_fast : wMomentFast 512 1344 3328 64 631 gramLines = moment631 := by decide +kernel
noncomputable def momentsBlock207 : List Int := [moment631]
theorem momentsBlock207_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (631+i) gramLines) = momentsBlock207 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock207, moment631_fast]
end Stage8Universal.D512
