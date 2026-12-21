import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 612
theorem moment612_fast : wMomentFast 512 1344 3328 64 612 gramLines = moment612 := by decide +kernel
noncomputable def momentsBlock188 : List Int := [moment612]
theorem momentsBlock188_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (612+i) gramLines) = momentsBlock188 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock188, moment612_fast]
end Stage8Universal.D512
