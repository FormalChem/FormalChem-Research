import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 775
theorem moment775_fast : wMomentFast 512 1344 3328 64 775 gramLines = moment775 := by decide +kernel
momentDef 776
theorem moment776_fast : wMomentFast 512 1344 3328 64 776 gramLines = moment776 := by decide +kernel
noncomputable def momentsBlock316 : List Int := [moment775, moment776]
theorem momentsBlock316_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (775+i) gramLines) = momentsBlock316 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock316, moment775_fast, moment776_fast]
end Stage8Universal.D512
