import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1005
theorem moment1005_fast : wMomentFast 512 1344 3328 64 1005 gramLines = moment1005 := by decide +kernel
momentDef 1006
theorem moment1006_fast : wMomentFast 512 1344 3328 64 1006 gramLines = moment1006 := by decide +kernel
noncomputable def momentsBlock431 : List Int := [moment1005, moment1006]
theorem momentsBlock431_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1005+i) gramLines) = momentsBlock431 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock431, moment1005_fast, moment1006_fast]
end Stage8Universal.D512
