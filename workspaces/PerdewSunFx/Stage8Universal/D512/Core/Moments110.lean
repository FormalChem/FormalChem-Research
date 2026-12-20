import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 492
theorem moment492_fast : wMomentFast 512 1344 3328 64 492 gramLines = moment492 := by decide +kernel
momentDef 493
theorem moment493_fast : wMomentFast 512 1344 3328 64 493 gramLines = moment493 := by decide +kernel
noncomputable def momentsBlock110 : List Int := [moment492, moment493]
theorem momentsBlock110_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (492+i) gramLines) = momentsBlock110 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock110, moment492_fast, moment493_fast]
end Stage8Universal.D512
