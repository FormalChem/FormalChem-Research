import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 999
theorem moment999_fast : wMomentFast 512 1344 3328 64 999 gramLines = moment999 := by decide +kernel
momentDef 1000
theorem moment1000_fast : wMomentFast 512 1344 3328 64 1000 gramLines = moment1000 := by decide +kernel
noncomputable def momentsBlock428 : List Int := [moment999, moment1000]
theorem momentsBlock428_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (999+i) gramLines) = momentsBlock428 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock428, moment999_fast, moment1000_fast]
end Stage8Universal.D512
