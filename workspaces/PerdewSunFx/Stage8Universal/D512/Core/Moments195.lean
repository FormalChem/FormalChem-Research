import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 619
theorem moment619_fast : wMomentFast 512 1344 3328 64 619 gramLines = moment619 := by decide +kernel
noncomputable def momentsBlock195 : List Int := [moment619]
theorem momentsBlock195_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (619+i) gramLines) = momentsBlock195 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock195, moment619_fast]
end Stage8Universal.D512
