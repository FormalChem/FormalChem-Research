import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 398
theorem moment398_fast : wMomentFast 512 1344 3328 64 398 gramLines = moment398 := by decide +kernel
momentDef 399
theorem moment399_fast : wMomentFast 512 1344 3328 64 399 gramLines = moment399 := by decide +kernel
noncomputable def momentsBlock63 : List Int := [moment398, moment399]
theorem momentsBlock63_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (398+i) gramLines) = momentsBlock63 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock63, moment398_fast, moment399_fast]
end Stage8Universal.D512
