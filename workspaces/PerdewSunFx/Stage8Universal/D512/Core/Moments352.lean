import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 847
theorem moment847_fast : wMomentFast 512 1344 3328 64 847 gramLines = moment847 := by decide +kernel
momentDef 848
theorem moment848_fast : wMomentFast 512 1344 3328 64 848 gramLines = moment848 := by decide +kernel
noncomputable def momentsBlock352 : List Int := [moment847, moment848]
theorem momentsBlock352_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (847+i) gramLines) = momentsBlock352 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock352, moment847_fast, moment848_fast]
end Stage8Universal.D512
