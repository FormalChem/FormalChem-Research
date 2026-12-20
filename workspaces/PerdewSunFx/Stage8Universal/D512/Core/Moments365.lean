import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 873
theorem moment873_fast : wMomentFast 512 1344 3328 64 873 gramLines = moment873 := by decide +kernel
momentDef 874
theorem moment874_fast : wMomentFast 512 1344 3328 64 874 gramLines = moment874 := by decide +kernel
noncomputable def momentsBlock365 : List Int := [moment873, moment874]
theorem momentsBlock365_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (873+i) gramLines) = momentsBlock365 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock365, moment873_fast, moment874_fast]
end Stage8Universal.D512
