import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 797
theorem moment797_fast : wMomentFast 512 1344 3328 64 797 gramLines = moment797 := by decide +kernel
momentDef 798
theorem moment798_fast : wMomentFast 512 1344 3328 64 798 gramLines = moment798 := by decide +kernel
noncomputable def momentsBlock327 : List Int := [moment797, moment798]
theorem momentsBlock327_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (797+i) gramLines) = momentsBlock327 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock327, moment797_fast, moment798_fast]
end Stage8Universal.D512
