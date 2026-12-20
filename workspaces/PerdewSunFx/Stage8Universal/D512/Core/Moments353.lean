import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 849
theorem moment849_fast : wMomentFast 512 1344 3328 64 849 gramLines = moment849 := by decide +kernel
momentDef 850
theorem moment850_fast : wMomentFast 512 1344 3328 64 850 gramLines = moment850 := by decide +kernel
noncomputable def momentsBlock353 : List Int := [moment849, moment850]
theorem momentsBlock353_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (849+i) gramLines) = momentsBlock353 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock353, moment849_fast, moment850_fast]
end Stage8Universal.D512
