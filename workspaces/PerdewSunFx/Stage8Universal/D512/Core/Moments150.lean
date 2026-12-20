import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 572
theorem moment572_fast : wMomentFast 512 1344 3328 64 572 gramLines = moment572 := by decide +kernel
momentDef 573
theorem moment573_fast : wMomentFast 512 1344 3328 64 573 gramLines = moment573 := by decide +kernel
noncomputable def momentsBlock150 : List Int := [moment572, moment573]
theorem momentsBlock150_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (572+i) gramLines) = momentsBlock150 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock150, moment572_fast, moment573_fast]
end Stage8Universal.D512
