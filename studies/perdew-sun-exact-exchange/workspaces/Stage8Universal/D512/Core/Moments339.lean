import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 821
theorem moment821_fast : wMomentFast 512 1344 3328 64 821 gramLines = moment821 := by decide +kernel
momentDef 822
theorem moment822_fast : wMomentFast 512 1344 3328 64 822 gramLines = moment822 := by decide +kernel
noncomputable def momentsBlock339 : List Int := [moment821, moment822]
theorem momentsBlock339_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (821+i) gramLines) = momentsBlock339 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock339, moment821_fast, moment822_fast]
end Stage8Universal.D512
