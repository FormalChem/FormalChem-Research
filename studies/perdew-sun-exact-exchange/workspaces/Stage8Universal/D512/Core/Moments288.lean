import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 719
theorem moment719_fast : wMomentFast 512 1344 3328 64 719 gramLines = moment719 := by decide +kernel
momentDef 720
theorem moment720_fast : wMomentFast 512 1344 3328 64 720 gramLines = moment720 := by decide +kernel
noncomputable def momentsBlock288 : List Int := [moment719, moment720]
theorem momentsBlock288_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (719+i) gramLines) = momentsBlock288 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock288, moment719_fast, moment720_fast]
end Stage8Universal.D512
