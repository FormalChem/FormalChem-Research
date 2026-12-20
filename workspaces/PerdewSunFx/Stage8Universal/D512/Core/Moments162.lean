import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 586
theorem moment586_fast : wMomentFast 512 1344 3328 64 586 gramLines = moment586 := by decide +kernel
noncomputable def momentsBlock162 : List Int := [moment586]
theorem momentsBlock162_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (586+i) gramLines) = momentsBlock162 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock162, moment586_fast]
end Stage8Universal.D512
