import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 657
theorem moment657_fast : wMomentFast 512 1344 3328 64 657 gramLines = moment657 := by decide +kernel
noncomputable def momentsBlock233 : List Int := [moment657]
theorem momentsBlock233_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (657+i) gramLines) = momentsBlock233 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock233, moment657_fast]
end Stage8Universal.D512
