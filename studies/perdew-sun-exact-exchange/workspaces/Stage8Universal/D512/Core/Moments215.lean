import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 639
theorem moment639_fast : wMomentFast 512 1344 3328 64 639 gramLines = moment639 := by decide +kernel
noncomputable def momentsBlock215 : List Int := [moment639]
theorem momentsBlock215_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (639+i) gramLines) = momentsBlock215 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock215, moment639_fast]
end Stage8Universal.D512
