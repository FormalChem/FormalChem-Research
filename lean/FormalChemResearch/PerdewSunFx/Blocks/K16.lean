module

public import FormalChemResearch.PerdewSunFx.RootKey
public import FormalChemResearch.PerdewSunFx.Blocks.S320
public import FormalChemResearch.PerdewSunFx.Blocks.S321
public import FormalChemResearch.PerdewSunFx.Blocks.S322
public import FormalChemResearch.PerdewSunFx.Blocks.S323

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

@[expose] def keys16 : List ℕ := [32, 82, 132, 182, 232, 282, 332, 382, 432, 482, 532, 582, 632, 682, 732, 782, 832, 882, 932, 982, 1032, 1082, 1132, 1182]

theorem known16 : Covered keys16 := by
  refine extend (record checkedR00 checkedA07 mat1_eq checkedM107 s_0_32 32 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR01 checkedA07 mat1_eq checkedM107 s_1_32 82 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR02 checkedA07 mat1_eq checkedM107 s_2_32 132 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR03 checkedA07 mat1_eq checkedM107 s_3_32 182 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR04 checkedA07 mat1_eq checkedM107 s_4_32 232 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR05 checkedA07 mat1_eq checkedM107 s_5_32 282 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR06 checkedA07 mat1_eq checkedM107 s_6_32 332 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR07 checkedA07 mat1_eq checkedM107 s_7_32 382 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR08 checkedA07 mat1_eq checkedM107 s_8_32 432 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR09 checkedA07 mat1_eq checkedM107 s_9_32 482 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR10 checkedA07 mat1_eq checkedM107 s_10_32 532 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR11 checkedA07 mat1_eq checkedM107 s_11_32 582 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR12 checkedA07 mat1_eq checkedM107 s_12_32 632 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR13 checkedA07 mat1_eq checkedM107 s_13_32 682 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR14 checkedA07 mat1_eq checkedM107 s_14_32 732 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR15 checkedA07 mat1_eq checkedM107 s_15_32 782 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR16 checkedA07 mat1_eq checkedM107 s_16_32 832 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR17 checkedA07 mat1_eq checkedM107 s_17_32 882 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR18 checkedA07 mat1_eq checkedM107 s_18_32 932 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR19 checkedA07 mat1_eq checkedM107 s_19_32 982 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR20 checkedA07 mat1_eq checkedM107 s_20_32 1032 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR21 checkedA07 mat1_eq checkedM107 s_21_32 1082 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR22 checkedA07 mat1_eq checkedM107 s_22_32 1132 rfl rfl rfl rfl (by decide +kernel)) ?_
  refine extend (record checkedR23 checkedA07 mat1_eq checkedM107 s_23_32 1182 rfl rfl rfl rfl (by decide +kernel)) ?_
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Blocks
