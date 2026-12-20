import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 989
theorem moment989_fast : wMomentFast 512 1344 3328 64 989 gramLines = moment989 := by decide +kernel
momentDef 990
theorem moment990_fast : wMomentFast 512 1344 3328 64 990 gramLines = moment990 := by decide +kernel
noncomputable def momentsBlock423 : List Int := [moment989, moment990]
theorem momentsBlock423_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (989+i) gramLines) = momentsBlock423 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock423, moment989_fast, moment990_fast]
end Stage8Universal.D512
