import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 584
theorem moment584_fast : wMomentFast 512 1344 3328 64 584 gramLines = moment584 := by decide +kernel
noncomputable def momentsBlock160 : List Int := [moment584]
theorem momentsBlock160_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (584+i) gramLines) = momentsBlock160 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock160, moment584_fast]
end Stage8Universal.D512
