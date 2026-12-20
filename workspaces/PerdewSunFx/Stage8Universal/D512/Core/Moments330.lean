import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 803
theorem moment803_fast : wMomentFast 512 1344 3328 64 803 gramLines = moment803 := by decide +kernel
momentDef 804
theorem moment804_fast : wMomentFast 512 1344 3328 64 804 gramLines = moment804 := by decide +kernel
noncomputable def momentsBlock330 : List Int := [moment803, moment804]
theorem momentsBlock330_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (803+i) gramLines) = momentsBlock330 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock330, moment803_fast, moment804_fast]
end Stage8Universal.D512
