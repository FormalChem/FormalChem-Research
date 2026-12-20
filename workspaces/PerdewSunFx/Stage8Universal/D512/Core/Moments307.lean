import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 757
theorem moment757_fast : wMomentFast 512 1344 3328 64 757 gramLines = moment757 := by decide +kernel
momentDef 758
theorem moment758_fast : wMomentFast 512 1344 3328 64 758 gramLines = moment758 := by decide +kernel
noncomputable def momentsBlock307 : List Int := [moment757, moment758]
theorem momentsBlock307_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (757+i) gramLines) = momentsBlock307 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock307, moment757_fast, moment758_fast]
end Stage8Universal.D512
