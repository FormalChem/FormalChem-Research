import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 871
theorem moment871_fast : wMomentFast 512 1344 3328 64 871 gramLines = moment871 := by decide +kernel
momentDef 872
theorem moment872_fast : wMomentFast 512 1344 3328 64 872 gramLines = moment872 := by decide +kernel
noncomputable def momentsBlock364 : List Int := [moment871, moment872]
theorem momentsBlock364_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (871+i) gramLines) = momentsBlock364 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock364, moment871_fast, moment872_fast]
end Stage8Universal.D512
