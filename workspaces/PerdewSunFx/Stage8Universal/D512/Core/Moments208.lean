import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 632
theorem moment632_fast : wMomentFast 512 1344 3328 64 632 gramLines = moment632 := by decide +kernel
noncomputable def momentsBlock208 : List Int := [moment632]
theorem momentsBlock208_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (632+i) gramLines) = momentsBlock208 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock208, moment632_fast]
end Stage8Universal.D512
