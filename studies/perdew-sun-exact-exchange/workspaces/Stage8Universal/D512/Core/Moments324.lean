import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 791
theorem moment791_fast : wMomentFast 512 1344 3328 64 791 gramLines = moment791 := by decide +kernel
momentDef 792
theorem moment792_fast : wMomentFast 512 1344 3328 64 792 gramLines = moment792 := by decide +kernel
noncomputable def momentsBlock324 : List Int := [moment791, moment792]
theorem momentsBlock324_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (791+i) gramLines) = momentsBlock324 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock324, moment791_fast, moment792_fast]
end Stage8Universal.D512
