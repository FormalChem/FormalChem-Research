import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 128
theorem moment128_fast : wMomentFast 512 1344 3328 64 128 gramLines = moment128 := by decide +kernel
momentDef 129
theorem moment129_fast : wMomentFast 512 1344 3328 64 129 gramLines = moment129 := by decide +kernel
momentDef 130
theorem moment130_fast : wMomentFast 512 1344 3328 64 130 gramLines = moment130 := by decide +kernel
momentDef 131
theorem moment131_fast : wMomentFast 512 1344 3328 64 131 gramLines = moment131 := by decide +kernel
momentDef 132
theorem moment132_fast : wMomentFast 512 1344 3328 64 132 gramLines = moment132 := by decide +kernel
momentDef 133
theorem moment133_fast : wMomentFast 512 1344 3328 64 133 gramLines = moment133 := by decide +kernel
momentDef 134
theorem moment134_fast : wMomentFast 512 1344 3328 64 134 gramLines = moment134 := by decide +kernel
momentDef 135
theorem moment135_fast : wMomentFast 512 1344 3328 64 135 gramLines = moment135 := by decide +kernel
noncomputable def momentsBlock8 : List Int := [moment128, moment129, moment130, moment131, moment132, moment133, moment134, moment135]
theorem momentsBlock8_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (128+i) gramLines) = momentsBlock8 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock8, moment128_fast, moment129_fast, moment130_fast, moment131_fast, moment132_fast, moment133_fast, moment134_fast, moment135_fast]
end Stage8Universal.D512
