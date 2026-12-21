import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 144
theorem moment144_fast : wMomentFast 512 1344 3328 64 144 gramLines = moment144 := by decide +kernel
momentDef 145
theorem moment145_fast : wMomentFast 512 1344 3328 64 145 gramLines = moment145 := by decide +kernel
momentDef 146
theorem moment146_fast : wMomentFast 512 1344 3328 64 146 gramLines = moment146 := by decide +kernel
momentDef 147
theorem moment147_fast : wMomentFast 512 1344 3328 64 147 gramLines = moment147 := by decide +kernel
momentDef 148
theorem moment148_fast : wMomentFast 512 1344 3328 64 148 gramLines = moment148 := by decide +kernel
momentDef 149
theorem moment149_fast : wMomentFast 512 1344 3328 64 149 gramLines = moment149 := by decide +kernel
momentDef 150
theorem moment150_fast : wMomentFast 512 1344 3328 64 150 gramLines = moment150 := by decide +kernel
momentDef 151
theorem moment151_fast : wMomentFast 512 1344 3328 64 151 gramLines = moment151 := by decide +kernel
noncomputable def momentsBlock10 : List Int := [moment144, moment145, moment146, moment147, moment148, moment149, moment150, moment151]
theorem momentsBlock10_eq_fast : ((List.range 8).map fun i => wMomentFast 512 1344 3328 64 (144+i) gramLines) = momentsBlock10 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock10, moment144_fast, moment145_fast, moment146_fast, moment147_fast, moment148_fast, moment149_fast, moment150_fast, moment151_fast]
end Stage8Universal.D512
