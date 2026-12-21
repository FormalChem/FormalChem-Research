import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 897
theorem moment897_fast : wMomentFast 512 1344 3328 64 897 gramLines = moment897 := by decide +kernel
momentDef 898
theorem moment898_fast : wMomentFast 512 1344 3328 64 898 gramLines = moment898 := by decide +kernel
noncomputable def momentsBlock377 : List Int := [moment897, moment898]
theorem momentsBlock377_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (897+i) gramLines) = momentsBlock377 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock377, moment897_fast, moment898_fast]
end Stage8Universal.D512
