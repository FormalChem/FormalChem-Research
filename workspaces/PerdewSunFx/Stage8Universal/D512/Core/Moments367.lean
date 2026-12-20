import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 877
theorem moment877_fast : wMomentFast 512 1344 3328 64 877 gramLines = moment877 := by decide +kernel
momentDef 878
theorem moment878_fast : wMomentFast 512 1344 3328 64 878 gramLines = moment878 := by decide +kernel
noncomputable def momentsBlock367 : List Int := [moment877, moment878]
theorem momentsBlock367_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (877+i) gramLines) = momentsBlock367 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock367, moment877_fast, moment878_fast]
end Stage8Universal.D512
