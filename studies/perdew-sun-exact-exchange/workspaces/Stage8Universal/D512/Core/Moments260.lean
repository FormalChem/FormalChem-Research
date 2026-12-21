import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 684
theorem moment684_fast : wMomentFast 512 1344 3328 64 684 gramLines = moment684 := by decide +kernel
noncomputable def momentsBlock260 : List Int := [moment684]
theorem momentsBlock260_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (684+i) gramLines) = momentsBlock260 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock260, moment684_fast]
end Stage8Universal.D512
