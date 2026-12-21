import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 701
theorem moment701_fast : wMomentFast 512 1344 3328 64 701 gramLines = moment701 := by decide +kernel
noncomputable def momentsBlock277 : List Int := [moment701]
theorem momentsBlock277_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (701+i) gramLines) = momentsBlock277 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock277, moment701_fast]
end Stage8Universal.D512
