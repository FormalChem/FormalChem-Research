import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 581
theorem moment581_fast : wMomentFast 512 1344 3328 64 581 gramLines = moment581 := by decide +kernel
noncomputable def momentsBlock157 : List Int := [moment581]
theorem momentsBlock157_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (581+i) gramLines) = momentsBlock157 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock157, moment581_fast]
end Stage8Universal.D512
