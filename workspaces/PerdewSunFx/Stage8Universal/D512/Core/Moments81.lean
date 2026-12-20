import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 434
theorem moment434_fast : wMomentFast 512 1344 3328 64 434 gramLines = moment434 := by decide +kernel
momentDef 435
theorem moment435_fast : wMomentFast 512 1344 3328 64 435 gramLines = moment435 := by decide +kernel
noncomputable def momentsBlock81 : List Int := [moment434, moment435]
theorem momentsBlock81_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (434+i) gramLines) = momentsBlock81 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock81, moment434_fast, moment435_fast]
end Stage8Universal.D512
