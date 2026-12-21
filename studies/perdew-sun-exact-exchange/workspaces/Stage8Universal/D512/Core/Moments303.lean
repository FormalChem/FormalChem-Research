import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 749
theorem moment749_fast : wMomentFast 512 1344 3328 64 749 gramLines = moment749 := by decide +kernel
momentDef 750
theorem moment750_fast : wMomentFast 512 1344 3328 64 750 gramLines = moment750 := by decide +kernel
noncomputable def momentsBlock303 : List Int := [moment749, moment750]
theorem momentsBlock303_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (749+i) gramLines) = momentsBlock303 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock303, moment749_fast, moment750_fast]
end Stage8Universal.D512
