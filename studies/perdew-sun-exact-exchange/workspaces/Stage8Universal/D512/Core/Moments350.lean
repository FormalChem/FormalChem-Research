import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 843
theorem moment843_fast : wMomentFast 512 1344 3328 64 843 gramLines = moment843 := by decide +kernel
momentDef 844
theorem moment844_fast : wMomentFast 512 1344 3328 64 844 gramLines = moment844 := by decide +kernel
noncomputable def momentsBlock350 : List Int := [moment843, moment844]
theorem momentsBlock350_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (843+i) gramLines) = momentsBlock350 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock350, moment843_fast, moment844_fast]
end Stage8Universal.D512
