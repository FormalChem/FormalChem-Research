import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 64
theorem moment64_fast : wMomentFast 512 1344 3328 64 64 gramLines = moment64 := by decide +kernel
momentDef 65
theorem moment65_fast : wMomentFast 512 1344 3328 64 65 gramLines = moment65 := by decide +kernel
momentDef 66
theorem moment66_fast : wMomentFast 512 1344 3328 64 66 gramLines = moment66 := by decide +kernel
momentDef 67
theorem moment67_fast : wMomentFast 512 1344 3328 64 67 gramLines = moment67 := by decide +kernel
momentDef 68
theorem moment68_fast : wMomentFast 512 1344 3328 64 68 gramLines = moment68 := by decide +kernel
momentDef 69
theorem moment69_fast : wMomentFast 512 1344 3328 64 69 gramLines = moment69 := by decide +kernel
momentDef 70
theorem moment70_fast : wMomentFast 512 1344 3328 64 70 gramLines = moment70 := by decide +kernel
momentDef 71
theorem moment71_fast : wMomentFast 512 1344 3328 64 71 gramLines = moment71 := by decide +kernel
momentDef 72
theorem moment72_fast : wMomentFast 512 1344 3328 64 72 gramLines = moment72 := by decide +kernel
momentDef 73
theorem moment73_fast : wMomentFast 512 1344 3328 64 73 gramLines = moment73 := by decide +kernel
momentDef 74
theorem moment74_fast : wMomentFast 512 1344 3328 64 74 gramLines = moment74 := by decide +kernel
momentDef 75
theorem moment75_fast : wMomentFast 512 1344 3328 64 75 gramLines = moment75 := by decide +kernel
momentDef 76
theorem moment76_fast : wMomentFast 512 1344 3328 64 76 gramLines = moment76 := by decide +kernel
momentDef 77
theorem moment77_fast : wMomentFast 512 1344 3328 64 77 gramLines = moment77 := by decide +kernel
momentDef 78
theorem moment78_fast : wMomentFast 512 1344 3328 64 78 gramLines = moment78 := by decide +kernel
momentDef 79
theorem moment79_fast : wMomentFast 512 1344 3328 64 79 gramLines = moment79 := by decide +kernel
noncomputable def momentsBlock4 : List Int := [moment64, moment65, moment66, moment67, moment68, moment69, moment70, moment71, moment72, moment73, moment74, moment75, moment76, moment77, moment78, moment79]
theorem momentsBlock4_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (64+i) gramLines) = momentsBlock4 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock4, moment64_fast, moment65_fast, moment66_fast, moment67_fast, moment68_fast, moment69_fast, moment70_fast, moment71_fast, moment72_fast, moment73_fast, moment74_fast, moment75_fast, moment76_fast, moment77_fast, moment78_fast, moment79_fast]
end Stage8Universal.D512
