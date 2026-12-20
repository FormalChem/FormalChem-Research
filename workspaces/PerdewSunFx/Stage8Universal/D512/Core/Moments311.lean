import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 765
theorem moment765_fast : wMomentFast 512 1344 3328 64 765 gramLines = moment765 := by decide +kernel
momentDef 766
theorem moment766_fast : wMomentFast 512 1344 3328 64 766 gramLines = moment766 := by decide +kernel
noncomputable def momentsBlock311 : List Int := [moment765, moment766]
theorem momentsBlock311_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (765+i) gramLines) = momentsBlock311 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock311, moment765_fast, moment766_fast]
end Stage8Universal.D512
