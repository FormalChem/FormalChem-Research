import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 48
theorem moment48_fast : wMomentFast 512 1344 3328 64 48 gramLines = moment48 := by decide +kernel
momentDef 49
theorem moment49_fast : wMomentFast 512 1344 3328 64 49 gramLines = moment49 := by decide +kernel
momentDef 50
theorem moment50_fast : wMomentFast 512 1344 3328 64 50 gramLines = moment50 := by decide +kernel
momentDef 51
theorem moment51_fast : wMomentFast 512 1344 3328 64 51 gramLines = moment51 := by decide +kernel
momentDef 52
theorem moment52_fast : wMomentFast 512 1344 3328 64 52 gramLines = moment52 := by decide +kernel
momentDef 53
theorem moment53_fast : wMomentFast 512 1344 3328 64 53 gramLines = moment53 := by decide +kernel
momentDef 54
theorem moment54_fast : wMomentFast 512 1344 3328 64 54 gramLines = moment54 := by decide +kernel
momentDef 55
theorem moment55_fast : wMomentFast 512 1344 3328 64 55 gramLines = moment55 := by decide +kernel
momentDef 56
theorem moment56_fast : wMomentFast 512 1344 3328 64 56 gramLines = moment56 := by decide +kernel
momentDef 57
theorem moment57_fast : wMomentFast 512 1344 3328 64 57 gramLines = moment57 := by decide +kernel
momentDef 58
theorem moment58_fast : wMomentFast 512 1344 3328 64 58 gramLines = moment58 := by decide +kernel
momentDef 59
theorem moment59_fast : wMomentFast 512 1344 3328 64 59 gramLines = moment59 := by decide +kernel
momentDef 60
theorem moment60_fast : wMomentFast 512 1344 3328 64 60 gramLines = moment60 := by decide +kernel
momentDef 61
theorem moment61_fast : wMomentFast 512 1344 3328 64 61 gramLines = moment61 := by decide +kernel
momentDef 62
theorem moment62_fast : wMomentFast 512 1344 3328 64 62 gramLines = moment62 := by decide +kernel
momentDef 63
theorem moment63_fast : wMomentFast 512 1344 3328 64 63 gramLines = moment63 := by decide +kernel
noncomputable def momentsBlock3 : List Int := [moment48, moment49, moment50, moment51, moment52, moment53, moment54, moment55, moment56, moment57, moment58, moment59, moment60, moment61, moment62, moment63]
theorem momentsBlock3_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (48+i) gramLines) = momentsBlock3 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock3, moment48_fast, moment49_fast, moment50_fast, moment51_fast, moment52_fast, moment53_fast, moment54_fast, moment55_fast, moment56_fast, moment57_fast, moment58_fast, moment59_fast, moment60_fast, moment61_fast, moment62_fast, moment63_fast]
end Stage8Universal.D512
