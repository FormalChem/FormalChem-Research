import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 965
theorem moment965_fast : wMomentFast 512 1344 3328 64 965 gramLines = moment965 := by decide +kernel
momentDef 966
theorem moment966_fast : wMomentFast 512 1344 3328 64 966 gramLines = moment966 := by decide +kernel
noncomputable def momentsBlock411 : List Int := [moment965, moment966]
theorem momentsBlock411_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (965+i) gramLines) = momentsBlock411 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock411, moment965_fast, moment966_fast]
end Stage8Universal.D512
