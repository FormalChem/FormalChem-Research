import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 715
theorem moment715_fast : wMomentFast 512 1344 3328 64 715 gramLines = moment715 := by decide +kernel
momentDef 716
theorem moment716_fast : wMomentFast 512 1344 3328 64 716 gramLines = moment716 := by decide +kernel
noncomputable def momentsBlock286 : List Int := [moment715, moment716]
theorem momentsBlock286_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (715+i) gramLines) = momentsBlock286 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock286, moment715_fast, moment716_fast]
end Stage8Universal.D512
