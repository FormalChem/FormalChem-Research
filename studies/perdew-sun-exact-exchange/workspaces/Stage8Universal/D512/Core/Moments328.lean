import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 799
theorem moment799_fast : wMomentFast 512 1344 3328 64 799 gramLines = moment799 := by decide +kernel
momentDef 800
theorem moment800_fast : wMomentFast 512 1344 3328 64 800 gramLines = moment800 := by decide +kernel
noncomputable def momentsBlock328 : List Int := [moment799, moment800]
theorem momentsBlock328_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (799+i) gramLines) = momentsBlock328 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock328, moment799_fast, moment800_fast]
end Stage8Universal.D512
