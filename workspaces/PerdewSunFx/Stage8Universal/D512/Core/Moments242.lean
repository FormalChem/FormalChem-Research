import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 666
theorem moment666_fast : wMomentFast 512 1344 3328 64 666 gramLines = moment666 := by decide +kernel
noncomputable def momentsBlock242 : List Int := [moment666]
theorem momentsBlock242_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (666+i) gramLines) = momentsBlock242 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock242, moment666_fast]
end Stage8Universal.D512
