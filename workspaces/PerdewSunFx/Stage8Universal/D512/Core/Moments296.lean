import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 735
theorem moment735_fast : wMomentFast 512 1344 3328 64 735 gramLines = moment735 := by decide +kernel
momentDef 736
theorem moment736_fast : wMomentFast 512 1344 3328 64 736 gramLines = moment736 := by decide +kernel
noncomputable def momentsBlock296 : List Int := [moment735, moment736]
theorem momentsBlock296_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (735+i) gramLines) = momentsBlock296 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock296, moment735_fast, moment736_fast]
end Stage8Universal.D512
