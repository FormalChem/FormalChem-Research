import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 665
theorem moment665_fast : wMomentFast 512 1344 3328 64 665 gramLines = moment665 := by decide +kernel
noncomputable def momentsBlock241 : List Int := [moment665]
theorem momentsBlock241_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (665+i) gramLines) = momentsBlock241 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock241, moment665_fast]
end Stage8Universal.D512
