import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 687
theorem moment687_fast : wMomentFast 512 1344 3328 64 687 gramLines = moment687 := by decide +kernel
noncomputable def momentsBlock263 : List Int := [moment687]
theorem momentsBlock263_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (687+i) gramLines) = momentsBlock263 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock263, moment687_fast]
end Stage8Universal.D512
