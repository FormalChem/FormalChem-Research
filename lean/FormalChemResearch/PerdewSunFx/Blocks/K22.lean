module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S380
public import FormalChemResearch.PerdewSunFx.Blocks.S381
public import FormalChemResearch.PerdewSunFx.Blocks.S382
public import FormalChemResearch.PerdewSunFx.Blocks.S383

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys22 : List ℕ := [38, 88, 138, 188, 238, 288, 338, 388, 438, 488, 538, 588, 638, 688, 738, 788, 838, 888, 938, 988, 1038, 1088, 1138, 1188]

theorem known22 : Covered keys22 := by
  refine extend (record checkedR00 checkedA13 mat1_eq checkedM113 s_0_38 38 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA13 mat1_eq checkedM113 s_1_38 88 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA13 mat1_eq checkedM113 s_2_38 138 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA13 mat1_eq checkedM113 s_3_38 188 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA13 mat1_eq checkedM113 s_4_38 238 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA13 mat1_eq checkedM113 s_5_38 288 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA13 mat1_eq checkedM113 s_6_38 338 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA13 mat1_eq checkedM113 s_7_38 388 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA13 mat1_eq checkedM113 s_8_38 438 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA13 mat1_eq checkedM113 s_9_38 488 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA13 mat1_eq checkedM113 s_10_38 538 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA13 mat1_eq checkedM113 s_11_38 588 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA13 mat1_eq checkedM113 s_12_38 638 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA13 mat1_eq checkedM113 s_13_38 688 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA13 mat1_eq checkedM113 s_14_38 738 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA13 mat1_eq checkedM113 s_15_38 788 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA13 mat1_eq checkedM113 s_16_38 838 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA13 mat1_eq checkedM113 s_17_38 888 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA13 mat1_eq checkedM113 s_18_38 938 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA13 mat1_eq checkedM113 s_19_38 988 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA13 mat1_eq checkedM113 s_20_38 1038 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA13 mat1_eq checkedM113 s_21_38 1088 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA13 mat1_eq checkedM113 s_22_38 1138 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA13 mat1_eq checkedM113 s_23_38 1188 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
