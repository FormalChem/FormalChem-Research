import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 654
theorem moment654_fast : wMomentFast 512 1344 3328 64 654 gramLines = moment654 := by decide +kernel
noncomputable def momentsBlock230 : List Int := [moment654]
theorem momentsBlock230_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (654+i) gramLines) = momentsBlock230 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock230, moment654_fast]
end Stage8Universal.D512
