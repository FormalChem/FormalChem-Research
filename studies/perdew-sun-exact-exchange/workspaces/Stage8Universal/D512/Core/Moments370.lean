import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 883
theorem moment883_fast : wMomentFast 512 1344 3328 64 883 gramLines = moment883 := by decide +kernel
momentDef 884
theorem moment884_fast : wMomentFast 512 1344 3328 64 884 gramLines = moment884 := by decide +kernel
noncomputable def momentsBlock370 : List Int := [moment883, moment884]
theorem momentsBlock370_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (883+i) gramLines) = momentsBlock370 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock370, moment883_fast, moment884_fast]
end Stage8Universal.D512
