import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1001
theorem moment1001_fast : wMomentFast 512 1344 3328 64 1001 gramLines = moment1001 := by decide +kernel
momentDef 1002
theorem moment1002_fast : wMomentFast 512 1344 3328 64 1002 gramLines = moment1002 := by decide +kernel
noncomputable def momentsBlock429 : List Int := [moment1001, moment1002]
theorem momentsBlock429_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1001+i) gramLines) = momentsBlock429 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock429, moment1001_fast, moment1002_fast]
end Stage8Universal.D512
