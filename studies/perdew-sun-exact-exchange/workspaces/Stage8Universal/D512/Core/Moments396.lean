import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 935
theorem moment935_fast : wMomentFast 512 1344 3328 64 935 gramLines = moment935 := by decide +kernel
momentDef 936
theorem moment936_fast : wMomentFast 512 1344 3328 64 936 gramLines = moment936 := by decide +kernel
noncomputable def momentsBlock396 : List Int := [moment935, moment936]
theorem momentsBlock396_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (935+i) gramLines) = momentsBlock396 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock396, moment935_fast, moment936_fast]
end Stage8Universal.D512
