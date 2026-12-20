import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 915
theorem moment915_fast : wMomentFast 512 1344 3328 64 915 gramLines = moment915 := by decide +kernel
momentDef 916
theorem moment916_fast : wMomentFast 512 1344 3328 64 916 gramLines = moment916 := by decide +kernel
noncomputable def momentsBlock386 : List Int := [moment915, moment916]
theorem momentsBlock386_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (915+i) gramLines) = momentsBlock386 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock386, moment915_fast, moment916_fast]
end Stage8Universal.D512
