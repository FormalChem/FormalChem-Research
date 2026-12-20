import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 743
theorem moment743_fast : wMomentFast 512 1344 3328 64 743 gramLines = moment743 := by decide +kernel
momentDef 744
theorem moment744_fast : wMomentFast 512 1344 3328 64 744 gramLines = moment744 := by decide +kernel
noncomputable def momentsBlock300 : List Int := [moment743, moment744]
theorem momentsBlock300_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (743+i) gramLines) = momentsBlock300 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock300, moment743_fast, moment744_fast]
end Stage8Universal.D512
