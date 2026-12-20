import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 785
theorem moment785_fast : wMomentFast 512 1344 3328 64 785 gramLines = moment785 := by decide +kernel
momentDef 786
theorem moment786_fast : wMomentFast 512 1344 3328 64 786 gramLines = moment786 := by decide +kernel
noncomputable def momentsBlock321 : List Int := [moment785, moment786]
theorem momentsBlock321_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (785+i) gramLines) = momentsBlock321 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock321, moment785_fast, moment786_fast]
end Stage8Universal.D512
