import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 96
theorem moment96_fast : wMomentFast 512 1344 3328 64 96 gramLines = moment96 := by decide +kernel
momentDef 97
theorem moment97_fast : wMomentFast 512 1344 3328 64 97 gramLines = moment97 := by decide +kernel
momentDef 98
theorem moment98_fast : wMomentFast 512 1344 3328 64 98 gramLines = moment98 := by decide +kernel
momentDef 99
theorem moment99_fast : wMomentFast 512 1344 3328 64 99 gramLines = moment99 := by decide +kernel
momentDef 100
theorem moment100_fast : wMomentFast 512 1344 3328 64 100 gramLines = moment100 := by decide +kernel
momentDef 101
theorem moment101_fast : wMomentFast 512 1344 3328 64 101 gramLines = moment101 := by decide +kernel
momentDef 102
theorem moment102_fast : wMomentFast 512 1344 3328 64 102 gramLines = moment102 := by decide +kernel
momentDef 103
theorem moment103_fast : wMomentFast 512 1344 3328 64 103 gramLines = moment103 := by decide +kernel
momentDef 104
theorem moment104_fast : wMomentFast 512 1344 3328 64 104 gramLines = moment104 := by decide +kernel
momentDef 105
theorem moment105_fast : wMomentFast 512 1344 3328 64 105 gramLines = moment105 := by decide +kernel
momentDef 106
theorem moment106_fast : wMomentFast 512 1344 3328 64 106 gramLines = moment106 := by decide +kernel
momentDef 107
theorem moment107_fast : wMomentFast 512 1344 3328 64 107 gramLines = moment107 := by decide +kernel
momentDef 108
theorem moment108_fast : wMomentFast 512 1344 3328 64 108 gramLines = moment108 := by decide +kernel
momentDef 109
theorem moment109_fast : wMomentFast 512 1344 3328 64 109 gramLines = moment109 := by decide +kernel
momentDef 110
theorem moment110_fast : wMomentFast 512 1344 3328 64 110 gramLines = moment110 := by decide +kernel
momentDef 111
theorem moment111_fast : wMomentFast 512 1344 3328 64 111 gramLines = moment111 := by decide +kernel
noncomputable def momentsBlock6 : List Int := [moment96, moment97, moment98, moment99, moment100, moment101, moment102, moment103, moment104, moment105, moment106, moment107, moment108, moment109, moment110, moment111]
theorem momentsBlock6_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (96+i) gramLines) = momentsBlock6 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock6, moment96_fast, moment97_fast, moment98_fast, moment99_fast, moment100_fast, moment101_fast, moment102_fast, moment103_fast, moment104_fast, moment105_fast, moment106_fast, moment107_fast, moment108_fast, moment109_fast, moment110_fast, moment111_fast]
end Stage8Universal.D512
