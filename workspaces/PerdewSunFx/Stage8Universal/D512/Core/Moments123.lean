import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 518
theorem moment518_fast : wMomentFast 512 1344 3328 64 518 gramLines = moment518 := by decide +kernel
momentDef 519
theorem moment519_fast : wMomentFast 512 1344 3328 64 519 gramLines = moment519 := by decide +kernel
noncomputable def momentsBlock123 : List Int := [moment518, moment519]
theorem momentsBlock123_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (518+i) gramLines) = momentsBlock123 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock123, moment518_fast, moment519_fast]
end Stage8Universal.D512
