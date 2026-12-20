import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 603
theorem moment603_fast : wMomentFast 512 1344 3328 64 603 gramLines = moment603 := by decide +kernel
noncomputable def momentsBlock179 : List Int := [moment603]
theorem momentsBlock179_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (603+i) gramLines) = momentsBlock179 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock179, moment603_fast]
end Stage8Universal.D512
