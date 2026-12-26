module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S480
public import FormalChemResearch.PerdewSunFx.Blocks.S481
public import FormalChemResearch.PerdewSunFx.Blocks.S490
public import FormalChemResearch.PerdewSunFx.Blocks.S491

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys30 : List ℕ := [698, 748, 798, 848, 898, 948, 998, 1048, 1098, 1148, 1198, 699, 749, 799, 849, 899, 949, 999, 1049, 1099, 1149, 1199]

theorem known30 : Covered keys30 := by
  refine extend (record checkedR13 checkedA23 mat1_eq checkedM123 s_13_48 698 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA23 mat1_eq checkedM123 s_14_48 748 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA23 mat1_eq checkedM123 s_15_48 798 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA23 mat1_eq checkedM123 s_16_48 848 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA23 mat1_eq checkedM123 s_17_48 898 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA23 mat1_eq checkedM123 s_18_48 948 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA23 mat1_eq checkedM123 s_19_48 998 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA23 mat1_eq checkedM123 s_20_48 1048 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA23 mat1_eq checkedM123 s_21_48 1098 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA23 mat1_eq checkedM123 s_22_48 1148 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA23 mat1_eq checkedM123 s_23_48 1198 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA24 mat1_eq checkedM124 s_13_49 699 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA24 mat1_eq checkedM124 s_14_49 749 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA24 mat1_eq checkedM124 s_15_49 799 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA24 mat1_eq checkedM124 s_16_49 849 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA24 mat1_eq checkedM124 s_17_49 899 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA24 mat1_eq checkedM124 s_18_49 949 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA24 mat1_eq checkedM124 s_19_49 999 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA24 mat1_eq checkedM124 s_20_49 1049 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA24 mat1_eq checkedM124 s_21_49 1099 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA24 mat1_eq checkedM124 s_22_49 1149 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA24 mat1_eq checkedM124 s_23_49 1199 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
