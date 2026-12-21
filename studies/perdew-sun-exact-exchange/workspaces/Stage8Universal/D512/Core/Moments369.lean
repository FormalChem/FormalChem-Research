import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 881
theorem moment881_fast : wMomentFast 512 1344 3328 64 881 gramLines = moment881 := by decide +kernel
momentDef 882
theorem moment882_fast : wMomentFast 512 1344 3328 64 882 gramLines = moment882 := by decide +kernel
noncomputable def momentsBlock369 : List Int := [moment881, moment882]
theorem momentsBlock369_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (881+i) gramLines) = momentsBlock369 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock369, moment881_fast, moment882_fast]
end Stage8Universal.D512
