import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 617
theorem moment617_fast : wMomentFast 512 1344 3328 64 617 gramLines = moment617 := by decide +kernel
noncomputable def momentsBlock193 : List Int := [moment617]
theorem momentsBlock193_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (617+i) gramLines) = momentsBlock193 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock193, moment617_fast]
end Stage8Universal.D512
