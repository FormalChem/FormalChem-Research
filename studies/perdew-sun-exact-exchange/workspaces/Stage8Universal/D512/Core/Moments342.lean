import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 827
theorem moment827_fast : wMomentFast 512 1344 3328 64 827 gramLines = moment827 := by decide +kernel
momentDef 828
theorem moment828_fast : wMomentFast 512 1344 3328 64 828 gramLines = moment828 := by decide +kernel
noncomputable def momentsBlock342 : List Int := [moment827, moment828]
theorem momentsBlock342_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (827+i) gramLines) = momentsBlock342 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock342, moment827_fast, moment828_fast]
end Stage8Universal.D512
