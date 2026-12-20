import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 676
theorem moment676_fast : wMomentFast 512 1344 3328 64 676 gramLines = moment676 := by decide +kernel
noncomputable def momentsBlock252 : List Int := [moment676]
theorem momentsBlock252_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (676+i) gramLines) = momentsBlock252 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock252, moment676_fast]
end Stage8Universal.D512
