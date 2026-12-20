import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 560
theorem moment560_fast : wMomentFast 512 1344 3328 64 560 gramLines = moment560 := by decide +kernel
momentDef 561
theorem moment561_fast : wMomentFast 512 1344 3328 64 561 gramLines = moment561 := by decide +kernel
noncomputable def momentsBlock144 : List Int := [moment560, moment561]
theorem momentsBlock144_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (560+i) gramLines) = momentsBlock144 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock144, moment560_fast, moment561_fast]
end Stage8Universal.D512
