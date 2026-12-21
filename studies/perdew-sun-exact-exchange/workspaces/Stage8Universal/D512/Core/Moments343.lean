import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 829
theorem moment829_fast : wMomentFast 512 1344 3328 64 829 gramLines = moment829 := by decide +kernel
momentDef 830
theorem moment830_fast : wMomentFast 512 1344 3328 64 830 gramLines = moment830 := by decide +kernel
noncomputable def momentsBlock343 : List Int := [moment829, moment830]
theorem momentsBlock343_eq_fast : ((List.range 2).map fun i => wMomentFast 512 1344 3328 64 (829+i) gramLines) = momentsBlock343 := by
  rw [show List.range 2 = [0, 1] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock343, moment829_fast, moment830_fast]
end Stage8Universal.D512
