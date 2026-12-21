import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 444
theorem moment444_fast : wMomentFast 512 1344 3328 64 444 gramLines = moment444 := by decide +kernel
momentDef 445
theorem moment445_fast : wMomentFast 512 1344 3328 64 445 gramLines = moment445 := by decide +kernel
noncomputable def momentsBlock86 : List Int := [moment444, moment445]
theorem momentsBlock86_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (444+i) gramLines) = momentsBlock86 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock86, moment444_fast, moment445_fast]
end Stage8Universal.D512
