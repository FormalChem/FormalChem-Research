import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 929
theorem moment929_fast : wMomentFast 512 1344 3328 64 929 gramLines = moment929 := by decide +kernel
momentDef 930
theorem moment930_fast : wMomentFast 512 1344 3328 64 930 gramLines = moment930 := by decide +kernel
noncomputable def momentsBlock393 : List Int := [moment929, moment930]
theorem momentsBlock393_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (929+i) gramLines) = momentsBlock393 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock393, moment929_fast, moment930_fast]
end Stage8Universal.D512
