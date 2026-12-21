import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 652
theorem moment652_fast : wMomentFast 512 1344 3328 64 652 gramLines = moment652 := by decide +kernel
noncomputable def momentsBlock228 : List Int := [moment652]
theorem momentsBlock228_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (652+i) gramLines) = momentsBlock228 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock228, moment652_fast]
end Stage8Universal.D512
