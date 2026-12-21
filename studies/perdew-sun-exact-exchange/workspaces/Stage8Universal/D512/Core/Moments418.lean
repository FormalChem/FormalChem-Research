import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 979
theorem moment979_fast : wMomentFast 512 1344 3328 64 979 gramLines = moment979 := by decide +kernel
momentDef 980
theorem moment980_fast : wMomentFast 512 1344 3328 64 980 gramLines = moment980 := by decide +kernel
noncomputable def momentsBlock418 : List Int := [moment979, moment980]
theorem momentsBlock418_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (979+i) gramLines) = momentsBlock418 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock418, moment979_fast, moment980_fast]
end Stage8Universal.D512
