import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 590
theorem moment590_fast : wMomentFast 512 1344 3328 64 590 gramLines = moment590 := by decide +kernel
noncomputable def momentsBlock166 : List Int := [moment590]
theorem momentsBlock166_eq_fast : ((List.range 1).map fun i => wMomentFast 512 1344 3328 64 (590+i) gramLines) = momentsBlock166 := by
  rw [show List.range 1 = [0] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock166, moment590_fast]
end Stage8Universal.D512
