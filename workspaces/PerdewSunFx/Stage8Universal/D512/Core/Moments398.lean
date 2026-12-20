import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 939
theorem moment939_fast : wMomentFast 512 1344 3328 64 939 gramLines = moment939 := by decide +kernel
momentDef 940
theorem moment940_fast : wMomentFast 512 1344 3328 64 940 gramLines = moment940 := by decide +kernel
noncomputable def momentsBlock398 : List Int := [moment939, moment940]
theorem momentsBlock398_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (939+i) gramLines) = momentsBlock398 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock398, moment939_fast, moment940_fast]
end Stage8Universal.D512
