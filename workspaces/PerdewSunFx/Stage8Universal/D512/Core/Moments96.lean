import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 464
theorem moment464_fast : wMomentFast 512 1344 3328 64 464 gramLines = moment464 := by decide +kernel
momentDef 465
theorem moment465_fast : wMomentFast 512 1344 3328 64 465 gramLines = moment465 := by decide +kernel
noncomputable def momentsBlock96 : List Int := [moment464, moment465]
theorem momentsBlock96_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (464+i) gramLines) = momentsBlock96 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock96, moment464_fast, moment465_fast]
end Stage8Universal.D512
