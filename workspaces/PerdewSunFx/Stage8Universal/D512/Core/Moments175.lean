import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 599
theorem moment599_fast : wMomentFast 512 1344 3328 64 599 gramLines = moment599 := by decide +kernel
noncomputable def momentsBlock175 : List Int := [moment599]
theorem momentsBlock175_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (599+i) gramLines) = momentsBlock175 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock175, moment599_fast]
end Stage8Universal.D512
