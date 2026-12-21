import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 899
theorem moment899_fast : wMomentFast 512 1344 3328 64 899 gramLines = moment899 := by decide +kernel
momentDef 900
theorem moment900_fast : wMomentFast 512 1344 3328 64 900 gramLines = moment900 := by decide +kernel
noncomputable def momentsBlock378 : List Int := [moment899, moment900]
theorem momentsBlock378_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (899+i) gramLines) = momentsBlock378 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock378, moment899_fast, moment900_fast]
end Stage8Universal.D512
