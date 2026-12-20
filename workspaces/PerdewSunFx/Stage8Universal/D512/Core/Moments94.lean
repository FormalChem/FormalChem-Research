import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 460
theorem moment460_fast : wMomentFast 512 1344 3328 64 460 gramLines = moment460 := by decide +kernel
momentDef 461
theorem moment461_fast : wMomentFast 512 1344 3328 64 461 gramLines = moment461 := by decide +kernel
noncomputable def momentsBlock94 : List Int := [moment460, moment461]
theorem momentsBlock94_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (460+i) gramLines) = momentsBlock94 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock94, moment460_fast, moment461_fast]
end Stage8Universal.D512
