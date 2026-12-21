import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 987
theorem moment987_fast : wMomentFast 512 1344 3328 64 987 gramLines = moment987 := by decide +kernel
momentDef 988
theorem moment988_fast : wMomentFast 512 1344 3328 64 988 gramLines = moment988 := by decide +kernel
noncomputable def momentsBlock422 : List Int := [moment987, moment988]
theorem momentsBlock422_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (987+i) gramLines) = momentsBlock422 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock422, moment987_fast, moment988_fast]
end Stage8Universal.D512
