import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 660
theorem moment660_fast : wMomentFast 512 1344 3328 64 660 gramLines = moment660 := by decide +kernel
noncomputable def momentsBlock236 : List Int := [moment660]
theorem momentsBlock236_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (660+i) gramLines) = momentsBlock236 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock236, moment660_fast]
end Stage8Universal.D512
