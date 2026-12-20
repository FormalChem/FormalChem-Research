import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 815
theorem moment815_fast : wMomentFast 512 1344 3328 64 815 gramLines = moment815 := by decide +kernel
momentDef 816
theorem moment816_fast : wMomentFast 512 1344 3328 64 816 gramLines = moment816 := by decide +kernel
noncomputable def momentsBlock336 : List Int := [moment815, moment816]
theorem momentsBlock336_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (815+i) gramLines) = momentsBlock336 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock336, moment815_fast, moment816_fast]
end Stage8Universal.D512
