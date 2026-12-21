import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 595
theorem moment595_fast : wMomentFast 512 1344 3328 64 595 gramLines = moment595 := by decide +kernel
noncomputable def momentsBlock171 : List Int := [moment595]
theorem momentsBlock171_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (595+i) gramLines) = momentsBlock171 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock171, moment595_fast]
end Stage8Universal.D512
