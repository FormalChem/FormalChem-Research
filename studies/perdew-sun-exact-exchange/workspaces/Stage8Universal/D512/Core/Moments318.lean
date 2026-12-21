import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 779
theorem moment779_fast : wMomentFast 512 1344 3328 64 779 gramLines = moment779 := by decide +kernel
momentDef 780
theorem moment780_fast : wMomentFast 512 1344 3328 64 780 gramLines = moment780 := by decide +kernel
noncomputable def momentsBlock318 : List Int := [moment779, moment780]
theorem momentsBlock318_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (779+i) gramLines) = momentsBlock318 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock318, moment779_fast, moment780_fast]
end Stage8Universal.D512
