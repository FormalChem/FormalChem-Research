import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 695
theorem moment695_fast : wMomentFast 512 1344 3328 64 695 gramLines = moment695 := by decide +kernel
noncomputable def momentsBlock271 : List Int := [moment695]
theorem momentsBlock271_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (695+i) gramLines) = momentsBlock271 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock271, moment695_fast]
end Stage8Universal.D512
