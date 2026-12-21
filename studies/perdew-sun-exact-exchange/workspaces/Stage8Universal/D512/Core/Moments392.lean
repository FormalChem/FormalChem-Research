import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 927
theorem moment927_fast : wMomentFast 512 1344 3328 64 927 gramLines = moment927 := by decide +kernel
momentDef 928
theorem moment928_fast : wMomentFast 512 1344 3328 64 928 gramLines = moment928 := by decide +kernel
noncomputable def momentsBlock392 : List Int := [moment927, moment928]
theorem momentsBlock392_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (927+i) gramLines) = momentsBlock392 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock392, moment927_fast, moment928_fast]
end Stage8Universal.D512
