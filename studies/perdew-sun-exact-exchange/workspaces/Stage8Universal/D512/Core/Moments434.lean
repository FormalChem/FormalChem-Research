import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 1011
theorem moment1011_fast : wMomentFast 512 1344 3328 64 1011 gramLines = moment1011 := by decide +kernel
momentDef 1012
theorem moment1012_fast : wMomentFast 512 1344 3328 64 1012 gramLines = moment1012 := by decide +kernel
noncomputable def momentsBlock434 : List Int := [moment1011, moment1012]
theorem momentsBlock434_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (1011+i) gramLines) = momentsBlock434 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock434, moment1011_fast, moment1012_fast]
end Stage8Universal.D512
