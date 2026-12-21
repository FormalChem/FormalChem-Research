import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 622
theorem moment622_fast : wMomentFast 512 1344 3328 64 622 gramLines = moment622 := by decide +kernel
noncomputable def momentsBlock198 : List Int := [moment622]
theorem momentsBlock198_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (622+i) gramLines) = momentsBlock198 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock198, moment622_fast]
end Stage8Universal.D512
