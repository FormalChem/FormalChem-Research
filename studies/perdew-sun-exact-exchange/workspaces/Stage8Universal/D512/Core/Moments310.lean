import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 763
theorem moment763_fast : wMomentFast 512 1344 3328 64 763 gramLines = moment763 := by decide +kernel
momentDef 764
theorem moment764_fast : wMomentFast 512 1344 3328 64 764 gramLines = moment764 := by decide +kernel
noncomputable def momentsBlock310 : List Int := [moment763, moment764]
theorem momentsBlock310_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (763+i) gramLines) = momentsBlock310 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock310, moment763_fast, moment764_fast]
end Stage8Universal.D512
