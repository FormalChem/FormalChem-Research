import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 891
theorem moment891_fast : wMomentFast 512 1344 3328 64 891 gramLines = moment891 := by decide +kernel
momentDef 892
theorem moment892_fast : wMomentFast 512 1344 3328 64 892 gramLines = moment892 := by decide +kernel
noncomputable def momentsBlock374 : List Int := [moment891, moment892]
theorem momentsBlock374_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (891+i) gramLines) = momentsBlock374 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock374, moment891_fast, moment892_fast]
end Stage8Universal.D512
