import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 683
theorem moment683_fast : wMomentFast 512 1344 3328 64 683 gramLines = moment683 := by decide +kernel
noncomputable def momentsBlock259 : List Int := [moment683]
theorem momentsBlock259_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (683+i) gramLines) = momentsBlock259 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock259, moment683_fast]
end Stage8Universal.D512
