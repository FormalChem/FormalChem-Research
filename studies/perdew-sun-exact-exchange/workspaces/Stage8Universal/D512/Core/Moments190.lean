import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 614
theorem moment614_fast : wMomentFast 512 1344 3328 64 614 gramLines = moment614 := by decide +kernel
noncomputable def momentsBlock190 : List Int := [moment614]
theorem momentsBlock190_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (614+i) gramLines) = momentsBlock190 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock190, moment614_fast]
end Stage8Universal.D512
