import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 504
theorem moment504_fast : wMomentFast 512 1344 3328 64 504 gramLines = moment504 := by decide +kernel
momentDef 505
theorem moment505_fast : wMomentFast 512 1344 3328 64 505 gramLines = moment505 := by decide +kernel
noncomputable def momentsBlock116 : List Int := [moment504, moment505]
theorem momentsBlock116_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (504+i) gramLines) = momentsBlock116 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock116, moment504_fast, moment505_fast]
end Stage8Universal.D512
