import Stage8Universal.D512.Core.MomentCache
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 16384
momentDef 32
theorem moment32_fast : wMomentFast 512 1344 3328 64 32 gramLines = moment32 := by decide +kernel
momentDef 33
theorem moment33_fast : wMomentFast 512 1344 3328 64 33 gramLines = moment33 := by decide +kernel
momentDef 34
theorem moment34_fast : wMomentFast 512 1344 3328 64 34 gramLines = moment34 := by decide +kernel
momentDef 35
theorem moment35_fast : wMomentFast 512 1344 3328 64 35 gramLines = moment35 := by decide +kernel
momentDef 36
theorem moment36_fast : wMomentFast 512 1344 3328 64 36 gramLines = moment36 := by decide +kernel
momentDef 37
theorem moment37_fast : wMomentFast 512 1344 3328 64 37 gramLines = moment37 := by decide +kernel
momentDef 38
theorem moment38_fast : wMomentFast 512 1344 3328 64 38 gramLines = moment38 := by decide +kernel
momentDef 39
theorem moment39_fast : wMomentFast 512 1344 3328 64 39 gramLines = moment39 := by decide +kernel
momentDef 40
theorem moment40_fast : wMomentFast 512 1344 3328 64 40 gramLines = moment40 := by decide +kernel
momentDef 41
theorem moment41_fast : wMomentFast 512 1344 3328 64 41 gramLines = moment41 := by decide +kernel
momentDef 42
theorem moment42_fast : wMomentFast 512 1344 3328 64 42 gramLines = moment42 := by decide +kernel
momentDef 43
theorem moment43_fast : wMomentFast 512 1344 3328 64 43 gramLines = moment43 := by decide +kernel
momentDef 44
theorem moment44_fast : wMomentFast 512 1344 3328 64 44 gramLines = moment44 := by decide +kernel
momentDef 45
theorem moment45_fast : wMomentFast 512 1344 3328 64 45 gramLines = moment45 := by decide +kernel
momentDef 46
theorem moment46_fast : wMomentFast 512 1344 3328 64 46 gramLines = moment46 := by decide +kernel
momentDef 47
theorem moment47_fast : wMomentFast 512 1344 3328 64 47 gramLines = moment47 := by decide +kernel
noncomputable def momentsBlock2 : List Int := [moment32, moment33, moment34, moment35, moment36, moment37, moment38, moment39, moment40, moment41, moment42, moment43, moment44, moment45, moment46, moment47]
theorem momentsBlock2_eq_fast : ((List.range 16).map fun i => wMomentFast 512 1344 3328 64 (32+i) gramLines) = momentsBlock2 := by
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.map_cons, List.map_nil, Nat.reduceAdd, momentsBlock2, moment32_fast, moment33_fast, moment34_fast, moment35_fast, moment36_fast, moment37_fast, moment38_fast, moment39_fast, moment40_fast, moment41_fast, moment42_fast, moment43_fast, moment44_fast, moment45_fast, moment46_fast, moment47_fast]
end Stage8Universal.D512
