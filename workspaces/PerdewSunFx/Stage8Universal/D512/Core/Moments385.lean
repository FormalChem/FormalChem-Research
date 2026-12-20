import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 913
theorem moment913_fast : wMomentFast 512 1344 3328 64 913 gramLines = moment913 := by decide +kernel
momentDef 914
theorem moment914_fast : wMomentFast 512 1344 3328 64 914 gramLines = moment914 := by decide +kernel
noncomputable def momentsBlock385 : List Int := [moment913, moment914]
theorem momentsBlock385_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (913+i) gramLines) = momentsBlock385 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock385, moment913_fast, moment914_fast]
end Stage8Universal.D512
