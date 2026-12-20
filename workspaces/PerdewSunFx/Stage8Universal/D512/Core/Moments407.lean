import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 957
theorem moment957_fast : wMomentFast 512 1344 3328 64 957 gramLines = moment957 := by decide +kernel
momentDef 958
theorem moment958_fast : wMomentFast 512 1344 3328 64 958 gramLines = moment958 := by decide +kernel
noncomputable def momentsBlock407 : List Int := [moment957, moment958]
theorem momentsBlock407_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (957+i) gramLines) = momentsBlock407 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock407, moment957_fast, moment958_fast]
end Stage8Universal.D512
