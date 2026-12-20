import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 474
theorem moment474_fast : wMomentFast 512 1344 3328 64 474 gramLines = moment474 := by decide +kernel
momentDef 475
theorem moment475_fast : wMomentFast 512 1344 3328 64 475 gramLines = moment475 := by decide +kernel
noncomputable def momentsBlock101 : List Int := [moment474, moment475]
theorem momentsBlock101_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (474+i) gramLines) = momentsBlock101 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock101, moment474_fast, moment475_fast]
end Stage8Universal.D512
