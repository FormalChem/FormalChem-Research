import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 680
theorem moment680_fast : wMomentFast 512 1344 3328 64 680 gramLines = moment680 := by decide +kernel
noncomputable def momentsBlock256 : List Int := [moment680]
theorem momentsBlock256_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (680+i) gramLines) = momentsBlock256 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock256, moment680_fast]
end Stage8Universal.D512
