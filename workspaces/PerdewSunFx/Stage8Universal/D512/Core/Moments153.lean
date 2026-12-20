import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 577
theorem moment577_fast : wMomentFast 512 1344 3328 64 577 gramLines = moment577 := by decide +kernel
noncomputable def momentsBlock153 : List Int := [moment577]
theorem momentsBlock153_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (577+i) gramLines) = momentsBlock153 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock153, moment577_fast]
end Stage8Universal.D512
