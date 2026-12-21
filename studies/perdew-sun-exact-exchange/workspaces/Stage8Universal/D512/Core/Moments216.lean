import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 640
theorem moment640_fast : wMomentFast 512 1344 3328 64 640 gramLines = moment640 := by decide +kernel
noncomputable def momentsBlock216 : List Int := [moment640]
theorem momentsBlock216_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (640+i) gramLines) = momentsBlock216 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock216, moment640_fast]
end Stage8Universal.D512
