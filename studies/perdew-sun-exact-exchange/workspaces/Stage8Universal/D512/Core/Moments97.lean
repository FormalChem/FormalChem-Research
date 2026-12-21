import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 466
theorem moment466_fast : wMomentFast 512 1344 3328 64 466 gramLines = moment466 := by decide +kernel
momentDef 467
theorem moment467_fast : wMomentFast 512 1344 3328 64 467 gramLines = moment467 := by decide +kernel
noncomputable def momentsBlock97 : List Int := [moment466, moment467]
theorem momentsBlock97_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (466+i) gramLines) = momentsBlock97 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock97, moment466_fast, moment467_fast]
end Stage8Universal.D512
