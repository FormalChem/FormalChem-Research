import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 534
theorem moment534_fast : wMomentFast 512 1344 3328 64 534 gramLines = moment534 := by decide +kernel
momentDef 535
theorem moment535_fast : wMomentFast 512 1344 3328 64 535 gramLines = moment535 := by decide +kernel
noncomputable def momentsBlock131 : List Int := [moment534, moment535]
theorem momentsBlock131_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (534+i) gramLines) = momentsBlock131 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock131, moment534_fast, moment535_fast]
end Stage8Universal.D512
