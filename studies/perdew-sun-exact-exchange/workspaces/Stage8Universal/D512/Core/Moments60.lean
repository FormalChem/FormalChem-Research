import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 392
theorem moment392_fast : wMomentFast 512 1344 3328 64 392 gramLines = moment392 := by decide +kernel
momentDef 393
theorem moment393_fast : wMomentFast 512 1344 3328 64 393 gramLines = moment393 := by decide +kernel
noncomputable def momentsBlock60 : List Int := [moment392, moment393]
theorem momentsBlock60_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (392+i) gramLines) = momentsBlock60 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock60, moment392_fast, moment393_fast]
end Stage8Universal.D512
