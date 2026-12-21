import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 112
theorem moment112_fast : wMomentFast 512 1344 3328 64 112 gramLines = moment112 := by decide +kernel
momentDef 113
theorem moment113_fast : wMomentFast 512 1344 3328 64 113 gramLines = moment113 := by decide +kernel
momentDef 114
theorem moment114_fast : wMomentFast 512 1344 3328 64 114 gramLines = moment114 := by decide +kernel
momentDef 115
theorem moment115_fast : wMomentFast 512 1344 3328 64 115 gramLines = moment115 := by decide +kernel
momentDef 116
theorem moment116_fast : wMomentFast 512 1344 3328 64 116 gramLines = moment116 := by decide +kernel
momentDef 117
theorem moment117_fast : wMomentFast 512 1344 3328 64 117 gramLines = moment117 := by decide +kernel
momentDef 118
theorem moment118_fast : wMomentFast 512 1344 3328 64 118 gramLines = moment118 := by decide +kernel
momentDef 119
theorem moment119_fast : wMomentFast 512 1344 3328 64 119 gramLines = moment119 := by decide +kernel
momentDef 120
theorem moment120_fast : wMomentFast 512 1344 3328 64 120 gramLines = moment120 := by decide +kernel
momentDef 121
theorem moment121_fast : wMomentFast 512 1344 3328 64 121 gramLines = moment121 := by decide +kernel
momentDef 122
theorem moment122_fast : wMomentFast 512 1344 3328 64 122 gramLines = moment122 := by decide +kernel
momentDef 123
theorem moment123_fast : wMomentFast 512 1344 3328 64 123 gramLines = moment123 := by decide +kernel
momentDef 124
theorem moment124_fast : wMomentFast 512 1344 3328 64 124 gramLines = moment124 := by decide +kernel
momentDef 125
theorem moment125_fast : wMomentFast 512 1344 3328 64 125 gramLines = moment125 := by decide +kernel
momentDef 126
theorem moment126_fast : wMomentFast 512 1344 3328 64 126 gramLines = moment126 := by decide +kernel
momentDef 127
theorem moment127_fast : wMomentFast 512 1344 3328 64 127 gramLines = moment127 := by decide +kernel
noncomputable def momentsBlock7 : List Int := [moment112, moment113, moment114, moment115, moment116, moment117, moment118, moment119, moment120, moment121, moment122, moment123, moment124, moment125, moment126, moment127]
theorem momentsBlock7_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (112+i) gramLines) = momentsBlock7 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock7, moment112_fast, moment113_fast, moment114_fast, moment115_fast, moment116_fast, moment117_fast, moment118_fast, moment119_fast, moment120_fast, moment121_fast, moment122_fast, moment123_fast, moment124_fast, moment125_fast, moment126_fast, moment127_fast]
end Stage8Universal.D512
