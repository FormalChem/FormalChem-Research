import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 831
theorem moment831_fast : wMomentFast 512 1344 3328 64 831 gramLines = moment831 := by decide +kernel
momentDef 832
theorem moment832_fast : wMomentFast 512 1344 3328 64 832 gramLines = moment832 := by decide +kernel
noncomputable def momentsBlock344 : List Int := [moment831, moment832]
theorem momentsBlock344_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (831+i) gramLines) = momentsBlock344 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock344, moment831_fast, moment832_fast]
end Stage8Universal.D512
