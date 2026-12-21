import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 859
theorem moment859_fast : wMomentFast 512 1344 3328 64 859 gramLines = moment859 := by decide +kernel
momentDef 860
theorem moment860_fast : wMomentFast 512 1344 3328 64 860 gramLines = moment860 := by decide +kernel
noncomputable def momentsBlock358 : List Int := [moment859, moment860]
theorem momentsBlock358_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (859+i) gramLines) = momentsBlock358 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock358, moment859_fast, moment860_fast]
end Stage8Universal.D512
