import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 454
theorem moment454_fast : wMomentFast 512 1344 3328 64 454 gramLines = moment454 := by decide +kernel
momentDef 455
theorem moment455_fast : wMomentFast 512 1344 3328 64 455 gramLines = moment455 := by decide +kernel
noncomputable def momentsBlock91 : List Int := [moment454, moment455]
theorem momentsBlock91_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (454+i) gramLines) = momentsBlock91 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock91, moment454_fast, moment455_fast]
end Stage8Universal.D512
