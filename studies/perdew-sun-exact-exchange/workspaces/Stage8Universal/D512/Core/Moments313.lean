import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 769
theorem moment769_fast : wMomentFast 512 1344 3328 64 769 gramLines = moment769 := by decide +kernel
momentDef 770
theorem moment770_fast : wMomentFast 512 1344 3328 64 770 gramLines = moment770 := by decide +kernel
noncomputable def momentsBlock313 : List Int := [moment769, moment770]
theorem momentsBlock313_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (769+i) gramLines) = momentsBlock313 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock313, moment769_fast, moment770_fast]
end Stage8Universal.D512
