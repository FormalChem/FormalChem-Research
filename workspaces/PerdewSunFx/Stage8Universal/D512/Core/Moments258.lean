import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 682
theorem moment682_fast : wMomentFast 512 1344 3328 64 682 gramLines = moment682 := by decide +kernel
noncomputable def momentsBlock258 : List Int := [moment682]
theorem momentsBlock258_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (682+i) gramLines) = momentsBlock258 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock258, moment682_fast]
end Stage8Universal.D512
