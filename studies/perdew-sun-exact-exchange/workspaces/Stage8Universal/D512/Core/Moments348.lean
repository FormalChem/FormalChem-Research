import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 839
theorem moment839_fast : wMomentFast 512 1344 3328 64 839 gramLines = moment839 := by decide +kernel
momentDef 840
theorem moment840_fast : wMomentFast 512 1344 3328 64 840 gramLines = moment840 := by decide +kernel
noncomputable def momentsBlock348 : List Int := [moment839, moment840]
theorem momentsBlock348_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (839+i) gramLines) = momentsBlock348 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock348, moment839_fast, moment840_fast]
end Stage8Universal.D512
