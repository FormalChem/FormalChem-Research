import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 442
theorem moment442_fast : wMomentFast 512 1344 3328 64 442 gramLines = moment442 := by decide +kernel
momentDef 443
theorem moment443_fast : wMomentFast 512 1344 3328 64 443 gramLines = moment443 := by decide +kernel
noncomputable def momentsBlock85 : List Int := [moment442, moment443]
theorem momentsBlock85_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (442+i) gramLines) = momentsBlock85 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock85, moment442_fast, moment443_fast]
end Stage8Universal.D512
