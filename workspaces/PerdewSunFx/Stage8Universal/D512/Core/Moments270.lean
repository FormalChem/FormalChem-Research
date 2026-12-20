import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 694
theorem moment694_fast : wMomentFast 512 1344 3328 64 694 gramLines = moment694 := by decide +kernel
noncomputable def momentsBlock270 : List Int := [moment694]
theorem momentsBlock270_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (694+i) gramLines) = momentsBlock270 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock270, moment694_fast]
end Stage8Universal.D512
