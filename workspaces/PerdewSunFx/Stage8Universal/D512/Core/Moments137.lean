import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 546
theorem moment546_fast : wMomentFast 512 1344 3328 64 546 gramLines = moment546 := by decide +kernel
momentDef 547
theorem moment547_fast : wMomentFast 512 1344 3328 64 547 gramLines = moment547 := by decide +kernel
noncomputable def momentsBlock137 : List Int := [moment546, moment547]
theorem momentsBlock137_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (546+i) gramLines) = momentsBlock137 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock137, moment546_fast, moment547_fast]
end Stage8Universal.D512
