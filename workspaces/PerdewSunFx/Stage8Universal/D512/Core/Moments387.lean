import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 917
theorem moment917_fast : wMomentFast 512 1344 3328 64 917 gramLines = moment917 := by decide +kernel
momentDef 918
theorem moment918_fast : wMomentFast 512 1344 3328 64 918 gramLines = moment918 := by decide +kernel
noncomputable def momentsBlock387 : List Int := [moment917, moment918]
theorem momentsBlock387_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (917+i) gramLines) = momentsBlock387 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock387, moment917_fast, moment918_fast]
end Stage8Universal.D512
