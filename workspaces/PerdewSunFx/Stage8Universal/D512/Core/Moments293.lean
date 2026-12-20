import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 729
theorem moment729_fast : wMomentFast 512 1344 3328 64 729 gramLines = moment729 := by decide +kernel
momentDef 730
theorem moment730_fast : wMomentFast 512 1344 3328 64 730 gramLines = moment730 := by decide +kernel
noncomputable def momentsBlock293 : List Int := [moment729, moment730]
theorem momentsBlock293_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (729+i) gramLines) = momentsBlock293 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock293, moment729_fast, moment730_fast]
end Stage8Universal.D512
