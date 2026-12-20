import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 949
theorem moment949_fast : wMomentFast 512 1344 3328 64 949 gramLines = moment949 := by decide +kernel
momentDef 950
theorem moment950_fast : wMomentFast 512 1344 3328 64 950 gramLines = moment950 := by decide +kernel
noncomputable def momentsBlock403 : List Int := [moment949, moment950]
theorem momentsBlock403_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (949+i) gramLines) = momentsBlock403 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock403, moment949_fast, moment950_fast]
end Stage8Universal.D512
