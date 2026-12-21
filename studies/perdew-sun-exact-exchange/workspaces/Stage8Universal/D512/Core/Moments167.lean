import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 591
theorem moment591_fast : wMomentFast 512 1344 3328 64 591 gramLines = moment591 := by decide +kernel
noncomputable def momentsBlock167 : List Int := [moment591]
theorem momentsBlock167_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (591+i) gramLines) = momentsBlock167 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock167, moment591_fast]
end Stage8Universal.D512
