import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 0
theorem moment0_fast : wMomentFast 512 1344 3328 64 0 gramLines = moment0 := by decide +kernel
momentDef 1
theorem moment1_fast : wMomentFast 512 1344 3328 64 1 gramLines = moment1 := by decide +kernel
momentDef 2
theorem moment2_fast : wMomentFast 512 1344 3328 64 2 gramLines = moment2 := by decide +kernel
momentDef 3
theorem moment3_fast : wMomentFast 512 1344 3328 64 3 gramLines = moment3 := by decide +kernel
momentDef 4
theorem moment4_fast : wMomentFast 512 1344 3328 64 4 gramLines = moment4 := by decide +kernel
momentDef 5
theorem moment5_fast : wMomentFast 512 1344 3328 64 5 gramLines = moment5 := by decide +kernel
momentDef 6
theorem moment6_fast : wMomentFast 512 1344 3328 64 6 gramLines = moment6 := by decide +kernel
momentDef 7
theorem moment7_fast : wMomentFast 512 1344 3328 64 7 gramLines = moment7 := by decide +kernel
momentDef 8
theorem moment8_fast : wMomentFast 512 1344 3328 64 8 gramLines = moment8 := by decide +kernel
momentDef 9
theorem moment9_fast : wMomentFast 512 1344 3328 64 9 gramLines = moment9 := by decide +kernel
momentDef 10
theorem moment10_fast : wMomentFast 512 1344 3328 64 10 gramLines = moment10 := by decide +kernel
momentDef 11
theorem moment11_fast : wMomentFast 512 1344 3328 64 11 gramLines = moment11 := by decide +kernel
momentDef 12
theorem moment12_fast : wMomentFast 512 1344 3328 64 12 gramLines = moment12 := by decide +kernel
momentDef 13
theorem moment13_fast : wMomentFast 512 1344 3328 64 13 gramLines = moment13 := by decide +kernel
momentDef 14
theorem moment14_fast : wMomentFast 512 1344 3328 64 14 gramLines = moment14 := by decide +kernel
momentDef 15
theorem moment15_fast : wMomentFast 512 1344 3328 64 15 gramLines = moment15 := by decide +kernel
noncomputable def momentsBlock0 : List Int := [moment0, moment1, moment2, moment3, moment4, moment5, moment6, moment7, moment8, moment9, moment10, moment11, moment12, moment13, moment14, moment15]
theorem momentsBlock0_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (0+i) gramLines) = momentsBlock0 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock0, moment0_fast, moment1_fast, moment2_fast, moment3_fast, moment4_fast, moment5_fast, moment6_fast, moment7_fast, moment8_fast, moment9_fast, moment10_fast, moment11_fast, moment12_fast, moment13_fast, moment14_fast, moment15_fast]
end Stage8Universal.D512
