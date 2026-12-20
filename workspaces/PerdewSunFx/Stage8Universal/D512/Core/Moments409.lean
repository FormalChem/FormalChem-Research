import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 961
theorem moment961_fast : wMomentFast 512 1344 3328 64 961 gramLines = moment961 := by decide +kernel
momentDef 962
theorem moment962_fast : wMomentFast 512 1344 3328 64 962 gramLines = moment962 := by decide +kernel
noncomputable def momentsBlock409 : List Int := [moment961, moment962]
theorem momentsBlock409_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (961+i) gramLines) = momentsBlock409 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock409, moment961_fast, moment962_fast]
end Stage8Universal.D512
