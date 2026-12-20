import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 655
theorem moment655_fast : wMomentFast 512 1344 3328 64 655 gramLines = moment655 := by decide +kernel
noncomputable def momentsBlock231 : List Int := [moment655]
theorem momentsBlock231_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (655+i) gramLines) = momentsBlock231 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock231, moment655_fast]
end Stage8Universal.D512
