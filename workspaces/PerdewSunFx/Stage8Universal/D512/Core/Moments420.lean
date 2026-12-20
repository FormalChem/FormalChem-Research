import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 983
theorem moment983_fast : wMomentFast 512 1344 3328 64 983 gramLines = moment983 := by decide +kernel
momentDef 984
theorem moment984_fast : wMomentFast 512 1344 3328 64 984 gramLines = moment984 := by decide +kernel
noncomputable def momentsBlock420 : List Int := [moment983, moment984]
theorem momentsBlock420_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (983+i) gramLines) = momentsBlock420 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock420, moment983_fast, moment984_fast]
end Stage8Universal.D512
