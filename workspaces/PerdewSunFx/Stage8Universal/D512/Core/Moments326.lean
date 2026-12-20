import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 795
theorem moment795_fast : wMomentFast 512 1344 3328 64 795 gramLines = moment795 := by decide +kernel
momentDef 796
theorem moment796_fast : wMomentFast 512 1344 3328 64 796 gramLines = moment796 := by decide +kernel
noncomputable def momentsBlock326 : List Int := [moment795, moment796]
theorem momentsBlock326_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (795+i) gramLines) = momentsBlock326 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock326, moment795_fast, moment796_fast]
end Stage8Universal.D512
