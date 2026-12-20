import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 753
theorem moment753_fast : wMomentFast 512 1344 3328 64 753 gramLines = moment753 := by decide +kernel
momentDef 754
theorem moment754_fast : wMomentFast 512 1344 3328 64 754 gramLines = moment754 := by decide +kernel
noncomputable def momentsBlock305 : List Int := [moment753, moment754]
theorem momentsBlock305_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (753+i) gramLines) = momentsBlock305 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock305, moment753_fast, moment754_fast]
end Stage8Universal.D512
