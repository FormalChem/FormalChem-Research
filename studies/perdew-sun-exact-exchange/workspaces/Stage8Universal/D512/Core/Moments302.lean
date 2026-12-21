import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 747
theorem moment747_fast : wMomentFast 512 1344 3328 64 747 gramLines = moment747 := by decide +kernel
momentDef 748
theorem moment748_fast : wMomentFast 512 1344 3328 64 748 gramLines = moment748 := by decide +kernel
noncomputable def momentsBlock302 : List Int := [moment747, moment748]
theorem momentsBlock302_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (747+i) gramLines) = momentsBlock302 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock302, moment747_fast, moment748_fast]
end Stage8Universal.D512
