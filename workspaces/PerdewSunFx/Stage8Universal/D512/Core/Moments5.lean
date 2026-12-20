import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 80
theorem moment80_fast : wMomentFast 512 1344 3328 64 80 gramLines = moment80 := by decide +kernel
momentDef 81
theorem moment81_fast : wMomentFast 512 1344 3328 64 81 gramLines = moment81 := by decide +kernel
momentDef 82
theorem moment82_fast : wMomentFast 512 1344 3328 64 82 gramLines = moment82 := by decide +kernel
momentDef 83
theorem moment83_fast : wMomentFast 512 1344 3328 64 83 gramLines = moment83 := by decide +kernel
momentDef 84
theorem moment84_fast : wMomentFast 512 1344 3328 64 84 gramLines = moment84 := by decide +kernel
momentDef 85
theorem moment85_fast : wMomentFast 512 1344 3328 64 85 gramLines = moment85 := by decide +kernel
momentDef 86
theorem moment86_fast : wMomentFast 512 1344 3328 64 86 gramLines = moment86 := by decide +kernel
momentDef 87
theorem moment87_fast : wMomentFast 512 1344 3328 64 87 gramLines = moment87 := by decide +kernel
momentDef 88
theorem moment88_fast : wMomentFast 512 1344 3328 64 88 gramLines = moment88 := by decide +kernel
momentDef 89
theorem moment89_fast : wMomentFast 512 1344 3328 64 89 gramLines = moment89 := by decide +kernel
momentDef 90
theorem moment90_fast : wMomentFast 512 1344 3328 64 90 gramLines = moment90 := by decide +kernel
momentDef 91
theorem moment91_fast : wMomentFast 512 1344 3328 64 91 gramLines = moment91 := by decide +kernel
momentDef 92
theorem moment92_fast : wMomentFast 512 1344 3328 64 92 gramLines = moment92 := by decide +kernel
momentDef 93
theorem moment93_fast : wMomentFast 512 1344 3328 64 93 gramLines = moment93 := by decide +kernel
momentDef 94
theorem moment94_fast : wMomentFast 512 1344 3328 64 94 gramLines = moment94 := by decide +kernel
momentDef 95
theorem moment95_fast : wMomentFast 512 1344 3328 64 95 gramLines = moment95 := by decide +kernel
noncomputable def momentsBlock5 : List Int := [moment80, moment81, moment82, moment83, moment84, moment85, moment86, moment87, moment88, moment89, moment90, moment91, moment92, moment93, moment94, moment95]
theorem momentsBlock5_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (80+i) gramLines) = momentsBlock5 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock5, moment80_fast, moment81_fast, moment82_fast, moment83_fast, moment84_fast, moment85_fast, moment86_fast, moment87_fast, moment88_fast, moment89_fast, moment90_fast, moment91_fast, moment92_fast, moment93_fast, moment94_fast, moment95_fast]
end Stage8Universal.D512
