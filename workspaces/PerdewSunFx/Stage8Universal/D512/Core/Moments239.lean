import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 663
theorem moment663_fast : wMomentFast 512 1344 3328 64 663 gramLines = moment663 := by decide +kernel
noncomputable def momentsBlock239 : List Int := [moment663]
theorem momentsBlock239_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (663+i) gramLines) = momentsBlock239 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock239, moment663_fast]
end Stage8Universal.D512
