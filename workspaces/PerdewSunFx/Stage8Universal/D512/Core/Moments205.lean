import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 629
theorem moment629_fast : wMomentFast 512 1344 3328 64 629 gramLines = moment629 := by decide +kernel
noncomputable def momentsBlock205 : List Int := [moment629]
theorem momentsBlock205_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (629+i) gramLines) = momentsBlock205 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock205, moment629_fast]
end Stage8Universal.D512
