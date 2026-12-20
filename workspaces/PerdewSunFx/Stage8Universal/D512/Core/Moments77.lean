import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 426
theorem moment426_fast : wMomentFast 512 1344 3328 64 426 gramLines = moment426 := by decide +kernel
momentDef 427
theorem moment427_fast : wMomentFast 512 1344 3328 64 427 gramLines = moment427 := by decide +kernel
noncomputable def momentsBlock77 : List Int := [moment426, moment427]
theorem momentsBlock77_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (426+i) gramLines) = momentsBlock77 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock77, moment426_fast, moment427_fast]
end Stage8Universal.D512
