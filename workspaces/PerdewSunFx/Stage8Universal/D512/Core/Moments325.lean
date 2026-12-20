import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 793
theorem moment793_fast : wMomentFast 512 1344 3328 64 793 gramLines = moment793 := by decide +kernel
momentDef 794
theorem moment794_fast : wMomentFast 512 1344 3328 64 794 gramLines = moment794 := by decide +kernel
noncomputable def momentsBlock325 : List Int := [moment793, moment794]
theorem momentsBlock325_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (793+i) gramLines) = momentsBlock325 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock325, moment793_fast, moment794_fast]
end Stage8Universal.D512
