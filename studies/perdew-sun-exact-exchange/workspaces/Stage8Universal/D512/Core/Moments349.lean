import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 841
theorem moment841_fast : wMomentFast 512 1344 3328 64 841 gramLines = moment841 := by decide +kernel
momentDef 842
theorem moment842_fast : wMomentFast 512 1344 3328 64 842 gramLines = moment842 := by decide +kernel
noncomputable def momentsBlock349 : List Int := [moment841, moment842]
theorem momentsBlock349_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (841+i) gramLines) = momentsBlock349 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock349, moment841_fast, moment842_fast]
end Stage8Universal.D512
