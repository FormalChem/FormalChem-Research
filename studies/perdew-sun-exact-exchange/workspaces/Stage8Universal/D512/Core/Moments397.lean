import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 937
theorem moment937_fast : wMomentFast 512 1344 3328 64 937 gramLines = moment937 := by decide +kernel
momentDef 938
theorem moment938_fast : wMomentFast 512 1344 3328 64 938 gramLines = moment938 := by decide +kernel
noncomputable def momentsBlock397 : List Int := [moment937, moment938]
theorem momentsBlock397_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (937+i) gramLines) = momentsBlock397 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock397, moment937_fast, moment938_fast]
end Stage8Universal.D512
