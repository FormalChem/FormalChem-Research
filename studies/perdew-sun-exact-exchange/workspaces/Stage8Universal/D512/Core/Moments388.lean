import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 919
theorem moment919_fast : wMomentFast 512 1344 3328 64 919 gramLines = moment919 := by decide +kernel
momentDef 920
theorem moment920_fast : wMomentFast 512 1344 3328 64 920 gramLines = moment920 := by decide +kernel
noncomputable def momentsBlock388 : List Int := [moment919, moment920]
theorem momentsBlock388_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (919+i) gramLines) = momentsBlock388 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock388, moment919_fast, moment920_fast]
end Stage8Universal.D512
