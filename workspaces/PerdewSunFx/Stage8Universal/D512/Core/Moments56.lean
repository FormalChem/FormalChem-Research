import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 384
theorem moment384_fast : wMomentFast 512 1344 3328 64 384 gramLines = moment384 := by decide +kernel
momentDef 385
theorem moment385_fast : wMomentFast 512 1344 3328 64 385 gramLines = moment385 := by decide +kernel
noncomputable def momentsBlock56 : List Int := [moment384, moment385]
theorem momentsBlock56_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (384+i) gramLines) = momentsBlock56 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock56, moment384_fast, moment385_fast]
end Stage8Universal.D512
