import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 711
theorem moment711_fast : wMomentFast 512 1344 3328 64 711 gramLines = moment711 := by decide +kernel
momentDef 712
theorem moment712_fast : wMomentFast 512 1344 3328 64 712 gramLines = moment712 := by decide +kernel
noncomputable def momentsBlock284 : List Int := [moment711, moment712]
theorem momentsBlock284_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (711+i) gramLines) = momentsBlock284 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock284, moment711_fast, moment712_fast]
end Stage8Universal.D512
