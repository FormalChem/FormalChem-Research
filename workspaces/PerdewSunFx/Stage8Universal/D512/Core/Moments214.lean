import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 638
theorem moment638_fast : wMomentFast 512 1344 3328 64 638 gramLines = moment638 := by decide +kernel
noncomputable def momentsBlock214 : List Int := [moment638]
theorem momentsBlock214_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (638+i) gramLines) = momentsBlock214 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock214, moment638_fast]
end Stage8Universal.D512
