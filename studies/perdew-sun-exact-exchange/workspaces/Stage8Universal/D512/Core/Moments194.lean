import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 618
theorem moment618_fast : wMomentFast 512 1344 3328 64 618 gramLines = moment618 := by decide +kernel
noncomputable def momentsBlock194 : List Int := [moment618]
theorem momentsBlock194_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (618+i) gramLines) = momentsBlock194 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock194, moment618_fast]
end Stage8Universal.D512
