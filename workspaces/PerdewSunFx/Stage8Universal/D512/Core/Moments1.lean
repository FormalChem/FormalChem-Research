import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 16
theorem moment16_fast : wMomentFast 512 1344 3328 64 16 gramLines = moment16 := by decide +kernel
momentDef 17
theorem moment17_fast : wMomentFast 512 1344 3328 64 17 gramLines = moment17 := by decide +kernel
momentDef 18
theorem moment18_fast : wMomentFast 512 1344 3328 64 18 gramLines = moment18 := by decide +kernel
momentDef 19
theorem moment19_fast : wMomentFast 512 1344 3328 64 19 gramLines = moment19 := by decide +kernel
momentDef 20
theorem moment20_fast : wMomentFast 512 1344 3328 64 20 gramLines = moment20 := by decide +kernel
momentDef 21
theorem moment21_fast : wMomentFast 512 1344 3328 64 21 gramLines = moment21 := by decide +kernel
momentDef 22
theorem moment22_fast : wMomentFast 512 1344 3328 64 22 gramLines = moment22 := by decide +kernel
momentDef 23
theorem moment23_fast : wMomentFast 512 1344 3328 64 23 gramLines = moment23 := by decide +kernel
momentDef 24
theorem moment24_fast : wMomentFast 512 1344 3328 64 24 gramLines = moment24 := by decide +kernel
momentDef 25
theorem moment25_fast : wMomentFast 512 1344 3328 64 25 gramLines = moment25 := by decide +kernel
momentDef 26
theorem moment26_fast : wMomentFast 512 1344 3328 64 26 gramLines = moment26 := by decide +kernel
momentDef 27
theorem moment27_fast : wMomentFast 512 1344 3328 64 27 gramLines = moment27 := by decide +kernel
momentDef 28
theorem moment28_fast : wMomentFast 512 1344 3328 64 28 gramLines = moment28 := by decide +kernel
momentDef 29
theorem moment29_fast : wMomentFast 512 1344 3328 64 29 gramLines = moment29 := by decide +kernel
momentDef 30
theorem moment30_fast : wMomentFast 512 1344 3328 64 30 gramLines = moment30 := by decide +kernel
momentDef 31
theorem moment31_fast : wMomentFast 512 1344 3328 64 31 gramLines = moment31 := by decide +kernel
noncomputable def momentsBlock1 : List Int := [moment16, moment17, moment18, moment19, moment20, moment21, moment22, moment23, moment24, moment25, moment26, moment27, moment28, moment29, moment30, moment31]
theorem momentsBlock1_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (16+i) gramLines) = momentsBlock1 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock1, moment16_fast, moment17_fast, moment18_fast, moment19_fast, moment20_fast, moment21_fast, moment22_fast, moment23_fast, moment24_fast, moment25_fast, moment26_fast, moment27_fast, moment28_fast, moment29_fast, moment30_fast, moment31_fast]
end Stage8Universal.D512
