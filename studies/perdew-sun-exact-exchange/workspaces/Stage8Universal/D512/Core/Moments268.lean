import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 692
theorem moment692_fast : wMomentFast 512 1344 3328 64 692 gramLines = moment692 := by decide +kernel
noncomputable def momentsBlock268 : List Int := [moment692]
theorem momentsBlock268_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (692+i) gramLines) = momentsBlock268 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock268, moment692_fast]
end Stage8Universal.D512
