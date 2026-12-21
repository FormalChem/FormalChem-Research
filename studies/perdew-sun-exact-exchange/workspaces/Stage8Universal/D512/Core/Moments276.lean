import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 700
theorem moment700_fast : wMomentFast 512 1344 3328 64 700 gramLines = moment700 := by decide +kernel
noncomputable def momentsBlock276 : List Int := [moment700]
theorem momentsBlock276_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (700+i) gramLines) = momentsBlock276 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock276, moment700_fast]
end Stage8Universal.D512
