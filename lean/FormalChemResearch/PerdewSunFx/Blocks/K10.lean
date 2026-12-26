module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S252
public import FormalChemResearch.PerdewSunFx.Blocks.S253
public import FormalChemResearch.PerdewSunFx.Blocks.S262
public import FormalChemResearch.PerdewSunFx.Blocks.S263

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys10 : List ℕ := [625, 675, 725, 775, 825, 875, 925, 975, 1025, 1075, 1125, 1175, 626, 676, 726, 776, 826, 876, 926, 976, 1026, 1076, 1126, 1176]

theorem known10 : Covered keys10 := by
  refine extend (record checkedR12 checkedA00 mat1_eq checkedM100 s_12_25 625 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA00 mat1_eq checkedM100 s_13_25 675 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA00 mat1_eq checkedM100 s_14_25 725 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA00 mat1_eq checkedM100 s_15_25 775 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA00 mat1_eq checkedM100 s_16_25 825 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA00 mat1_eq checkedM100 s_17_25 875 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA00 mat1_eq checkedM100 s_18_25 925 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA00 mat1_eq checkedM100 s_19_25 975 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA00 mat1_eq checkedM100 s_20_25 1025 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA00 mat1_eq checkedM100 s_21_25 1075 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA00 mat1_eq checkedM100 s_22_25 1125 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA00 mat1_eq checkedM100 s_23_25 1175 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA01 mat1_eq checkedM101 s_12_26 626 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA01 mat1_eq checkedM101 s_13_26 676 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA01 mat1_eq checkedM101 s_14_26 726 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA01 mat1_eq checkedM101 s_15_26 776 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA01 mat1_eq checkedM101 s_16_26 826 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA01 mat1_eq checkedM101 s_17_26 876 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA01 mat1_eq checkedM101 s_18_26 926 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA01 mat1_eq checkedM101 s_19_26 976 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA01 mat1_eq checkedM101 s_20_26 1026 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA01 mat1_eq checkedM101 s_21_26 1076 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA01 mat1_eq checkedM101 s_22_26 1126 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA01 mat1_eq checkedM101 s_23_26 1176 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
