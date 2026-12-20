import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 955
theorem moment955_fast : wMomentFast 512 1344 3328 64 955 gramLines = moment955 := by decide +kernel
momentDef 956
theorem moment956_fast : wMomentFast 512 1344 3328 64 956 gramLines = moment956 := by decide +kernel
noncomputable def momentsBlock406 : List Int := [moment955, moment956]
theorem momentsBlock406_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (955+i) gramLines) = momentsBlock406 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock406, moment955_fast, moment956_fast]
end Stage8Universal.D512
