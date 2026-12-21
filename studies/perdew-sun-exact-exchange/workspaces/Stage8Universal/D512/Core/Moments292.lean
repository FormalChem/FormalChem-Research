import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 727
theorem moment727_fast : wMomentFast 512 1344 3328 64 727 gramLines = moment727 := by decide +kernel
momentDef 728
theorem moment728_fast : wMomentFast 512 1344 3328 64 728 gramLines = moment728 := by decide +kernel
noncomputable def momentsBlock292 : List Int := [moment727, moment728]
theorem momentsBlock292_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (727+i) gramLines) = momentsBlock292 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock292, moment727_fast, moment728_fast]
end Stage8Universal.D512
