import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 823
theorem moment823_fast : wMomentFast 512 1344 3328 64 823 gramLines = moment823 := by decide +kernel
momentDef 824
theorem moment824_fast : wMomentFast 512 1344 3328 64 824 gramLines = moment824 := by decide +kernel
noncomputable def momentsBlock340 : List Int := [moment823, moment824]
theorem momentsBlock340_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (823+i) gramLines) = momentsBlock340 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock340, moment823_fast, moment824_fast]
end Stage8Universal.D512
