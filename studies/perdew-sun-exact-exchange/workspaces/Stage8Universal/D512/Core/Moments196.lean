import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 620
theorem moment620_fast : wMomentFast 512 1344 3328 64 620 gramLines = moment620 := by decide +kernel
noncomputable def momentsBlock196 : List Int := [moment620]
theorem momentsBlock196_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (620+i) gramLines) = momentsBlock196 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock196, moment620_fast]
end Stage8Universal.D512
