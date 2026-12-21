import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 408
theorem moment408_fast : wMomentFast 512 1344 3328 64 408 gramLines = moment408 := by decide +kernel
momentDef 409
theorem moment409_fast : wMomentFast 512 1344 3328 64 409 gramLines = moment409 := by decide +kernel
noncomputable def momentsBlock68 : List Int := [moment408, moment409]
theorem momentsBlock68_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (408+i) gramLines) = momentsBlock68 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock68, moment408_fast, moment409_fast]
end Stage8Universal.D512
