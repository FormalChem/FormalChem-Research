import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 767
theorem moment767_fast : wMomentFast 512 1344 3328 64 767 gramLines = moment767 := by decide +kernel
momentDef 768
theorem moment768_fast : wMomentFast 512 1344 3328 64 768 gramLines = moment768 := by decide +kernel
noncomputable def momentsBlock312 : List Int := [moment767, moment768]
theorem momentsBlock312_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (767+i) gramLines) = momentsBlock312 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock312, moment767_fast, moment768_fast]
end Stage8Universal.D512
