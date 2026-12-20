import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 809
theorem moment809_fast : wMomentFast 512 1344 3328 64 809 gramLines = moment809 := by decide +kernel
momentDef 810
theorem moment810_fast : wMomentFast 512 1344 3328 64 810 gramLines = moment810 := by decide +kernel
noncomputable def momentsBlock333 : List Int := [moment809, moment810]
theorem momentsBlock333_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (809+i) gramLines) = momentsBlock333 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock333, moment809_fast, moment810_fast]
end Stage8Universal.D512
