import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 388
theorem moment388_fast : wMomentFast 512 1344 3328 64 388 gramLines = moment388 := by decide +kernel
momentDef 389
theorem moment389_fast : wMomentFast 512 1344 3328 64 389 gramLines = moment389 := by decide +kernel
noncomputable def momentsBlock58 : List Int := [moment388, moment389]
theorem momentsBlock58_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (388+i) gramLines) = momentsBlock58 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock58, moment388_fast, moment389_fast]
end Stage8Universal.D512
