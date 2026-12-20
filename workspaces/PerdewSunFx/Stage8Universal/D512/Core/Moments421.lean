import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 985
theorem moment985_fast : wMomentFast 512 1344 3328 64 985 gramLines = moment985 := by decide +kernel
momentDef 986
theorem moment986_fast : wMomentFast 512 1344 3328 64 986 gramLines = moment986 := by decide +kernel
noncomputable def momentsBlock421 : List Int := [moment985, moment986]
theorem momentsBlock421_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (985+i) gramLines) = momentsBlock421 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock421, moment985_fast, moment986_fast]
end Stage8Universal.D512
