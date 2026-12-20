import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 530
theorem moment530_fast : wMomentFast 512 1344 3328 64 530 gramLines = moment530 := by decide +kernel
momentDef 531
theorem moment531_fast : wMomentFast 512 1344 3328 64 531 gramLines = moment531 := by decide +kernel
noncomputable def momentsBlock129 : List Int := [moment530, moment531]
theorem momentsBlock129_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (530+i) gramLines) = momentsBlock129 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock129, moment530_fast, moment531_fast]
end Stage8Universal.D512
