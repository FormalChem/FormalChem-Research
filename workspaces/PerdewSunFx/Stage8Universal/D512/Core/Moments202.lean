import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 626
theorem moment626_fast : wMomentFast 512 1344 3328 64 626 gramLines = moment626 := by decide +kernel
noncomputable def momentsBlock202 : List Int := [moment626]
theorem momentsBlock202_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (626+i) gramLines) = momentsBlock202 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock202, moment626_fast]
end Stage8Universal.D512
