import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 494
theorem moment494_fast : wMomentFast 512 1344 3328 64 494 gramLines = moment494 := by decide +kernel
momentDef 495
theorem moment495_fast : wMomentFast 512 1344 3328 64 495 gramLines = moment495 := by decide +kernel
noncomputable def momentsBlock111 : List Int := [moment494, moment495]
theorem momentsBlock111_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (494+i) gramLines) = momentsBlock111 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock111, moment494_fast, moment495_fast]
end Stage8Universal.D512
