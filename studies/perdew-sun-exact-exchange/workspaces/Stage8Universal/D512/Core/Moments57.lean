import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 386
theorem moment386_fast : wMomentFast 512 1344 3328 64 386 gramLines = moment386 := by decide +kernel
momentDef 387
theorem moment387_fast : wMomentFast 512 1344 3328 64 387 gramLines = moment387 := by decide +kernel
noncomputable def momentsBlock57 : List Int := [moment386, moment387]
theorem momentsBlock57_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (386+i) gramLines) = momentsBlock57 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock57, moment386_fast, moment387_fast]
end Stage8Universal.D512
