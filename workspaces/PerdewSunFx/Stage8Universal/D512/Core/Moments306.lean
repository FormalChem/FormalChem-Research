import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 755
theorem moment755_fast : wMomentFast 512 1344 3328 64 755 gramLines = moment755 := by decide +kernel
momentDef 756
theorem moment756_fast : wMomentFast 512 1344 3328 64 756 gramLines = moment756 := by decide +kernel
noncomputable def momentsBlock306 : List Int := [moment755, moment756]
theorem momentsBlock306_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (755+i) gramLines) = momentsBlock306 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock306, moment755_fast, moment756_fast]
end Stage8Universal.D512
