import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 995
theorem moment995_fast : wMomentFast 512 1344 3328 64 995 gramLines = moment995 := by decide +kernel
momentDef 996
theorem moment996_fast : wMomentFast 512 1344 3328 64 996 gramLines = moment996 := by decide +kernel
noncomputable def momentsBlock426 : List Int := [moment995, moment996]
theorem momentsBlock426_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (995+i) gramLines) = momentsBlock426 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock426, moment995_fast, moment996_fast]
end Stage8Universal.D512
