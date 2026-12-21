import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 656
theorem moment656_fast : wMomentFast 512 1344 3328 64 656 gramLines = moment656 := by decide +kernel
noncomputable def momentsBlock232 : List Int := [moment656]
theorem momentsBlock232_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (656+i) gramLines) = momentsBlock232 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock232, moment656_fast]
end Stage8Universal.D512
