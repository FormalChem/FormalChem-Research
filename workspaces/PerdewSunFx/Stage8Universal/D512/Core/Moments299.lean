import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 741
theorem moment741_fast : wMomentFast 512 1344 3328 64 741 gramLines = moment741 := by decide +kernel
momentDef 742
theorem moment742_fast : wMomentFast 512 1344 3328 64 742 gramLines = moment742 := by decide +kernel
noncomputable def momentsBlock299 : List Int := [moment741, moment742]
theorem momentsBlock299_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (741+i) gramLines) = momentsBlock299 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock299, moment741_fast, moment742_fast]
end Stage8Universal.D512
