import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 651
theorem moment651_fast : wMomentFast 512 1344 3328 64 651 gramLines = moment651 := by decide +kernel
noncomputable def momentsBlock227 : List Int := [moment651]
theorem momentsBlock227_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (651+i) gramLines) = momentsBlock227 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock227, moment651_fast]
end Stage8Universal.D512
