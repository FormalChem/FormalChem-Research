import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 905
theorem moment905_fast : wMomentFast 512 1344 3328 64 905 gramLines = moment905 := by decide +kernel
momentDef 906
theorem moment906_fast : wMomentFast 512 1344 3328 64 906 gramLines = moment906 := by decide +kernel
noncomputable def momentsBlock381 : List Int := [moment905, moment906]
theorem momentsBlock381_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (905+i) gramLines) = momentsBlock381 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock381, moment905_fast, moment906_fast]
end Stage8Universal.D512
