import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 420
theorem moment420_fast : wMomentFast 512 1344 3328 64 420 gramLines = moment420 := by decide +kernel
momentDef 421
theorem moment421_fast : wMomentFast 512 1344 3328 64 421 gramLines = moment421 := by decide +kernel
noncomputable def momentsBlock74 : List Int := [moment420, moment421]
theorem momentsBlock74_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (420+i) gramLines) = momentsBlock74 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock74, moment420_fast, moment421_fast]
end Stage8Universal.D512
