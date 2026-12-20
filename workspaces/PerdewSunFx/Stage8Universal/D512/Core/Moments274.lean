import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 698
theorem moment698_fast : wMomentFast 512 1344 3328 64 698 gramLines = moment698 := by decide +kernel
noncomputable def momentsBlock274 : List Int := [moment698]
theorem momentsBlock274_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (698+i) gramLines) = momentsBlock274 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock274, moment698_fast]
end Stage8Universal.D512
