import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 925
theorem moment925_fast : wMomentFast 512 1344 3328 64 925 gramLines = moment925 := by decide +kernel
momentDef 926
theorem moment926_fast : wMomentFast 512 1344 3328 64 926 gramLines = moment926 := by decide +kernel
noncomputable def momentsBlock391 : List Int := [moment925, moment926]
theorem momentsBlock391_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (925+i) gramLines) = momentsBlock391 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock391, moment925_fast, moment926_fast]
end Stage8Universal.D512
