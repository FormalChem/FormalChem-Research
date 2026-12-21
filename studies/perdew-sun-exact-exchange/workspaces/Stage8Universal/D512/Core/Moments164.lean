import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 588
theorem moment588_fast : wMomentFast 512 1344 3328 64 588 gramLines = moment588 := by decide +kernel
noncomputable def momentsBlock164 : List Int := [moment588]
theorem momentsBlock164_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (588+i) gramLines) = momentsBlock164 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock164, moment588_fast]
end Stage8Universal.D512
