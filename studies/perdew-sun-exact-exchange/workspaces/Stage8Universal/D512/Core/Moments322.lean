import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 787
theorem moment787_fast : wMomentFast 512 1344 3328 64 787 gramLines = moment787 := by decide +kernel
momentDef 788
theorem moment788_fast : wMomentFast 512 1344 3328 64 788 gramLines = moment788 := by decide +kernel
noncomputable def momentsBlock322 : List Int := [moment787, moment788]
theorem momentsBlock322_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (787+i) gramLines) = momentsBlock322 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock322, moment787_fast, moment788_fast]
end Stage8Universal.D512
