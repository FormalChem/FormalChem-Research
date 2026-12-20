import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 971
theorem moment971_fast : wMomentFast 512 1344 3328 64 971 gramLines = moment971 := by decide +kernel
momentDef 972
theorem moment972_fast : wMomentFast 512 1344 3328 64 972 gramLines = moment972 := by decide +kernel
noncomputable def momentsBlock414 : List Int := [moment971, moment972]
theorem momentsBlock414_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (971+i) gramLines) = momentsBlock414 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock414, moment971_fast, moment972_fast]
end Stage8Universal.D512
