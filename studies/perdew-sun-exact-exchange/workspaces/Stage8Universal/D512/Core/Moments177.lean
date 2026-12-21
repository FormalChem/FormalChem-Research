import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 601
theorem moment601_fast : wMomentFast 512 1344 3328 64 601 gramLines = moment601 := by decide +kernel
noncomputable def momentsBlock177 : List Int := [moment601]
theorem momentsBlock177_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (601+i) gramLines) = momentsBlock177 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock177, moment601_fast]
end Stage8Universal.D512
