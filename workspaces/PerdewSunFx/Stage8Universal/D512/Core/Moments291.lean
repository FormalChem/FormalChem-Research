import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 725
theorem moment725_fast : wMomentFast 512 1344 3328 64 725 gramLines = moment725 := by decide +kernel
momentDef 726
theorem moment726_fast : wMomentFast 512 1344 3328 64 726 gramLines = moment726 := by decide +kernel
noncomputable def momentsBlock291 : List Int := [moment725, moment726]
theorem momentsBlock291_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (725+i) gramLines) = momentsBlock291 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock291, moment725_fast, moment726_fast]
end Stage8Universal.D512
