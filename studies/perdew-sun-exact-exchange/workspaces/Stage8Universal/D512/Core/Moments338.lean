import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 819
theorem moment819_fast : wMomentFast 512 1344 3328 64 819 gramLines = moment819 := by decide +kernel
momentDef 820
theorem moment820_fast : wMomentFast 512 1344 3328 64 820 gramLines = moment820 := by decide +kernel
noncomputable def momentsBlock338 : List Int := [moment819, moment820]
theorem momentsBlock338_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (819+i) gramLines) = momentsBlock338 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock338, moment819_fast, moment820_fast]
end Stage8Universal.D512
