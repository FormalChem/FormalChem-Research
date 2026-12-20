import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 653
theorem moment653_fast : wMomentFast 512 1344 3328 64 653 gramLines = moment653 := by decide +kernel
noncomputable def momentsBlock229 : List Int := [moment653]
theorem momentsBlock229_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (653+i) gramLines) = momentsBlock229 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock229, moment653_fast]
end Stage8Universal.D512
