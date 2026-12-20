import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 448
theorem moment448_fast : wMomentFast 512 1344 3328 64 448 gramLines = moment448 := by decide +kernel
momentDef 449
theorem moment449_fast : wMomentFast 512 1344 3328 64 449 gramLines = moment449 := by decide +kernel
noncomputable def momentsBlock88 : List Int := [moment448, moment449]
theorem momentsBlock88_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (448+i) gramLines) = momentsBlock88 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock88, moment448_fast, moment449_fast]
end Stage8Universal.D512
