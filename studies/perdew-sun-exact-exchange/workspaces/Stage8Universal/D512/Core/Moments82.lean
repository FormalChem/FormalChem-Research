import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 436
theorem moment436_fast : wMomentFast 512 1344 3328 64 436 gramLines = moment436 := by decide +kernel
momentDef 437
theorem moment437_fast : wMomentFast 512 1344 3328 64 437 gramLines = moment437 := by decide +kernel
noncomputable def momentsBlock82 : List Int := [moment436, moment437]
theorem momentsBlock82_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (436+i) gramLines) = momentsBlock82 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock82, moment436_fast, moment437_fast]
end Stage8Universal.D512
