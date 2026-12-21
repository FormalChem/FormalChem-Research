import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 661
theorem moment661_fast : wMomentFast 512 1344 3328 64 661 gramLines = moment661 := by decide +kernel
noncomputable def momentsBlock237 : List Int := [moment661]
theorem momentsBlock237_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (661+i) gramLines) = momentsBlock237 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock237, moment661_fast]
end Stage8Universal.D512
