import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 462
theorem moment462_fast : wMomentFast 512 1344 3328 64 462 gramLines = moment462 := by decide +kernel
momentDef 463
theorem moment463_fast : wMomentFast 512 1344 3328 64 463 gramLines = moment463 := by decide +kernel
noncomputable def momentsBlock95 : List Int := [moment462, moment463]
theorem momentsBlock95_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (462+i) gramLines) = momentsBlock95 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock95, moment462_fast, moment463_fast]
end Stage8Universal.D512
