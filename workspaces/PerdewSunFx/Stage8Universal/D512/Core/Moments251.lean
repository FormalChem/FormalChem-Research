import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 675
theorem moment675_fast : wMomentFast 512 1344 3328 64 675 gramLines = moment675 := by decide +kernel
noncomputable def momentsBlock251 : List Int := [moment675]
theorem momentsBlock251_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (675+i) gramLines) = momentsBlock251 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock251, moment675_fast]
end Stage8Universal.D512
