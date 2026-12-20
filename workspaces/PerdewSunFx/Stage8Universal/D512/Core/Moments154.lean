import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 578
theorem moment578_fast : wMomentFast 512 1344 3328 64 578 gramLines = moment578 := by decide +kernel
noncomputable def momentsBlock154 : List Int := [moment578]
theorem momentsBlock154_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (578+i) gramLines) = momentsBlock154 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock154, moment578_fast]
end Stage8Universal.D512
