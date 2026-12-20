import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 889
theorem moment889_fast : wMomentFast 512 1344 3328 64 889 gramLines = moment889 := by decide +kernel
momentDef 890
theorem moment890_fast : wMomentFast 512 1344 3328 64 890 gramLines = moment890 := by decide +kernel
noncomputable def momentsBlock373 : List Int := [moment889, moment890]
theorem momentsBlock373_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (889+i) gramLines) = momentsBlock373 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock373, moment889_fast, moment890_fast]
end Stage8Universal.D512
