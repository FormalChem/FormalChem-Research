import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 943
theorem moment943_fast : wMomentFast 512 1344 3328 64 943 gramLines = moment943 := by decide +kernel
momentDef 944
theorem moment944_fast : wMomentFast 512 1344 3328 64 944 gramLines = moment944 := by decide +kernel
noncomputable def momentsBlock400 : List Int := [moment943, moment944]
theorem momentsBlock400_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (943+i) gramLines) = momentsBlock400 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock400, moment943_fast, moment944_fast]
end Stage8Universal.D512
