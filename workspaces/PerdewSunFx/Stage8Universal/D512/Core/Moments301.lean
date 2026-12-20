import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 745
theorem moment745_fast : wMomentFast 512 1344 3328 64 745 gramLines = moment745 := by decide +kernel
momentDef 746
theorem moment746_fast : wMomentFast 512 1344 3328 64 746 gramLines = moment746 := by decide +kernel
noncomputable def momentsBlock301 : List Int := [moment745, moment746]
theorem momentsBlock301_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (745+i) gramLines) = momentsBlock301 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock301, moment745_fast, moment746_fast]
end Stage8Universal.D512
