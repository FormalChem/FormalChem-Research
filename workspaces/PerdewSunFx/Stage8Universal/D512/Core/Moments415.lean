import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 973
theorem moment973_fast : wMomentFast 512 1344 3328 64 973 gramLines = moment973 := by decide +kernel
momentDef 974
theorem moment974_fast : wMomentFast 512 1344 3328 64 974 gramLines = moment974 := by decide +kernel
noncomputable def momentsBlock415 : List Int := [moment973, moment974]
theorem momentsBlock415_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (973+i) gramLines) = momentsBlock415 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock415, moment973_fast, moment974_fast]
end Stage8Universal.D512
