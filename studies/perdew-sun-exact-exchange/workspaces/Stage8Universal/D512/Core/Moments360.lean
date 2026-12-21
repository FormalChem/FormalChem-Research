import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 863
theorem moment863_fast : wMomentFast 512 1344 3328 64 863 gramLines = moment863 := by decide +kernel
momentDef 864
theorem moment864_fast : wMomentFast 512 1344 3328 64 864 gramLines = moment864 := by decide +kernel
noncomputable def momentsBlock360 : List Int := [moment863, moment864]
theorem momentsBlock360_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (863+i) gramLines) = momentsBlock360 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock360, moment863_fast, moment864_fast]
end Stage8Universal.D512
