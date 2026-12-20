import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 857
theorem moment857_fast : wMomentFast 512 1344 3328 64 857 gramLines = moment857 := by decide +kernel
momentDef 858
theorem moment858_fast : wMomentFast 512 1344 3328 64 858 gramLines = moment858 := by decide +kernel
noncomputable def momentsBlock357 : List Int := [moment857, moment858]
theorem momentsBlock357_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (857+i) gramLines) = momentsBlock357 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock357, moment857_fast, moment858_fast]
end Stage8Universal.D512
