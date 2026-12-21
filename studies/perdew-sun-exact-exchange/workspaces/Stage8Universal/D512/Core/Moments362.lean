import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 867
theorem moment867_fast : wMomentFast 512 1344 3328 64 867 gramLines = moment867 := by decide +kernel
momentDef 868
theorem moment868_fast : wMomentFast 512 1344 3328 64 868 gramLines = moment868 := by decide +kernel
noncomputable def momentsBlock362 : List Int := [moment867, moment868]
theorem momentsBlock362_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (867+i) gramLines) = momentsBlock362 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock362, moment867_fast, moment868_fast]
end Stage8Universal.D512
