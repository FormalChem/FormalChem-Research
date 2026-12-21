import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 789
theorem moment789_fast : wMomentFast 512 1344 3328 64 789 gramLines = moment789 := by decide +kernel
momentDef 790
theorem moment790_fast : wMomentFast 512 1344 3328 64 790 gramLines = moment790 := by decide +kernel
noncomputable def momentsBlock323 : List Int := [moment789, moment790]
theorem momentsBlock323_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (789+i) gramLines) = momentsBlock323 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock323, moment789_fast, moment790_fast]
end Stage8Universal.D512
