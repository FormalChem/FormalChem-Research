import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 516
theorem moment516_fast : wMomentFast 512 1344 3328 64 516 gramLines = moment516 := by decide +kernel
momentDef 517
theorem moment517_fast : wMomentFast 512 1344 3328 64 517 gramLines = moment517 := by decide +kernel
noncomputable def momentsBlock122 : List Int := [moment516, moment517]
theorem momentsBlock122_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (516+i) gramLines) = momentsBlock122 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock122, moment516_fast, moment517_fast]
end Stage8Universal.D512
