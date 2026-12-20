import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 670
theorem moment670_fast : wMomentFast 512 1344 3328 64 670 gramLines = moment670 := by decide +kernel
noncomputable def momentsBlock246 : List Int := [moment670]
theorem momentsBlock246_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (670+i) gramLines) = momentsBlock246 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock246, moment670_fast]
end Stage8Universal.D512
